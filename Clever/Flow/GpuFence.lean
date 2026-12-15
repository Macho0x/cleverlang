import Clever.Flow.IR

/-!
# Clever.Flow.GpuFence — where the host waits for queued CUDA launches (`clever cuda`)

`runtime/clever_cuda.c` queues a launch whose buffers all live in device memory
(`clv_cuda_device_alloc`) on its stream and returns at once; `clv_cuda_sync()` waits for
every queued launch and traps if one of them trapped. Until then the host must not look:
the launch's writes may not have happened, and its trap not yet been reported.

`insert` adds a call of `clv_cuda_sync` (through its stub) to a host function wherever a
launch may still be queued and the next instruction could observe it: a memory access, a
call of a function that touches memory (other than a launch), a `par` region, a trap or the
function's end. Scalar instructions, calls of memory-free functions (`memoryFree`) and control
flow between launches do not wait, so a loop of launches over device buffers (the layers of a
model, say) is queued whole and the host waits once. No function returns with a launch
queued, so a call needs nothing from its callee. A launch that copies host memory waits
inside the runtime as before, so this only matters for device buffers.

The analysis follows the structured control flow: a block's end may see a launch queued on
its fall-through or on any branch to its label; a loop's head may see one queued before the
loop or, conservatively, whenever its body launches.
-/

namespace Clever.Flow.GpuFence

/-- The host's fence: the launch stubs' `clever_cuda_sync`, which calls the runtime's
`clv_cuda_sync` (`Backend.Cuda.emitStubs`). -/
def fenceName : String := "clever_cuda_sync"

def fence : Inst := .call .extern [] fenceName []

/-- Every instruction, nested bodies included. -/
partial def flat (is : List Inst) : List Inst := is.flatMap fun i => match i with
  | .block _ b | .loop _ b => i :: flat b
  | .ite _ t e => i :: (flat t ++ flat e)
  | .switch _ _ as d => i :: flat (as.flatMap (·.2) ++ d)
  | i => [i]

/-- Instructions that only compute in registers or choose the path, or launch, or call a
function of `pure`. -/
def waitless (launches pure : List String) : Inst → Bool
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov .. | .addr ..
  | .dataAddr .. | .alloca .. | .assume .. | .prim .. | .brIf .. | .br .. | .ite .. | .switch ..
  | .block .. | .loop .. => true
  | .call .extern _ n _ => launches.contains n
  | .call .direct _ n _ => pure.contains n
  | _ => false

/-- The functions of `m` that touch no memory, launch nothing and return normally or trap:
every instruction of theirs is `waitless` or a return (a trap aborts the program, which a
queued launch cannot observe), calling only each other. -/
def memoryFree (m : Module) : List String := Id.run do
  let mut pure : List String := []
  for _ in [: m.funcs.length + 1] do
    let next := m.funcs.filter fun f =>
      (flat f.body).all fun i => match i with
        | .ret .. | .trap .. => true
        | .call .extern .. => false
        | i => waitless [] pure i
    let names := next.map (·.name)
    if names.length == pure.length then break
    pure := names
  return pure

partial def launches (L : List String) (is : List Inst) : Bool := is.any fun
  | .call .extern _ n _ => L.contains n
  | .block _ b | .loop _ b => launches L b
  | .ite _ t e => launches L t || launches L e
  | .switch _ _ as d => as.any (launches L ·.2) || launches L d
  | _ => false

/-- `is` with the fences it needs when a launch may be queued at its start (`pending`); and
whether one may be queued when it falls through. The state holds the labels some branch
reaches with a launch maybe queued. -/
partial def walk (L P : List String) (pending : Bool) :
    List Inst → StateM (List String) (List Inst × Bool)
  | [] => pure ([], pending)
  | i :: rest => do
    let wait := pending && !waitless L P i
    let pending := pending && !wait
    let hot (l : String) : StateM (List String) Unit := modify fun s => if s.contains l then s else l :: s
    let (i', pending) ← match i with
      | .call .extern _ n _ => pure (i, pending || L.contains n)
      | .block l b => do
        let (b', fall) ← walk L P pending b
        pure (.block l b', fall || (← get).contains l)
      | .loop l b => do
        let (b', fall) ← walk L P (pending || launches L b) b
        pure (.loop l b', fall)
      | .ite c t e => do
        let (t', pt) ← walk L P pending t
        let (e', pe) ← walk L P pending e
        pure (.ite c t' e', pt || pe)
      | .switch c w as d => do
        let mut as' := #[]
        let mut any := false
        for (ks, b) in as do
          let (b', pb) ← walk L P pending b
          as' := as'.push (ks, b'); any := any || pb
        let (d', pd) ← walk L P pending d
        pure (.switch c w as'.toList d', any || pd)
      | .br l => do
        if pending then hot l
        pure (i, false)
      | .brIf _ l => do
        if pending then hot l
        pure (i, pending)
      | i => pure (i, pending)
    let (rest', fall) ← walk L P pending rest
    pure ((if wait then [fence] else []) ++ i' :: rest', fall)

/-- `m` with the fences its functions need, given the names of its launch stubs. -/
def insert (m : Module) (launchStubs : List String) : Module :=
  if launchStubs.isEmpty then m else
  let pure := memoryFree m
  let funcs := m.funcs.map fun f =>
    let ((body, fall), _) := (walk launchStubs pure false f.body).run []
    { f with body := if fall then body ++ [fence] else body }
  { m with funcs, imports := m.imports ++ [{ name := fenceName, params := [], results := [] }] }

end Clever.Flow.GpuFence
