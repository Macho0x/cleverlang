import Lean
import Clever.Flow.ValidateProofs
import Clever.Flow.ValidateSound
import Clever.Flow.ValidateMemSem
import Clever.Prim.BoundsProofs
/-!
Axiom audit of the translation validator's proofs (SPEC-v3 §6.12):

* the value rules (`Clever/Flow/ValidateProofs.lean`) and the path-fact rules;
* the soundness of the walker against `FlowSem` (`Clever/Flow/ValidateSem.lean`,
  `Clever/Flow/ValidateSound.lean`), up to the end-to-end theorems `checkFunc_sound`
  (branches and joins), `checkFunc_sound_straight`, and `checkFunc_sound_cf` /
  `checkFunc_sound_lin` / `checkFunc_sound_blocks` (blocks, loops, `br`, `brIf`, `assume`,
  ghost code and the guards the linear engine removed);
* memory/region semantics, cell cache soundness (`Validate.Reg`/`dropCells`/`hoist`),
  direct-call/module semantics, and end-to-end inlining replay soundness
  (`Clever/Flow/ValidateMemSem.lean`, up to `expandInlined_refinesMod`);
  every theorem of those files is listed.

Checked twice: when the file is elaborated (`lake env lean proofs/validate_audit.lean`
fails if a theorem is missing or depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`), and by `main`, run by `proofs/check.sh`:

    lake env lean --run proofs/validate_audit.lean

which prints every theorem with its axioms and exits nonzero on the same conditions (no
`sorryAx`, no `Lean.ofReduceBool`).
-/
open Lean

def required : List Name := [
  -- value rules
  `Clever.Flow.Validate.binNat_lt, `Clever.Flow.Validate.binRng_sound,
  `Clever.Flow.Validate.selfOp_sound, `Clever.Flow.Validate.refineRng_sound,
  `Clever.Flow.Validate.refineRng_swap, `Clever.Flow.Validate.cmpRel_sound,
  `Clever.Flow.Validate.chain_sound, `Clever.Flow.Validate.implies_sound,
  `Clever.Flow.Validate.symm_sound, `Clever.Flow.Validate.add_comm,
  `Clever.Flow.Validate.mul_comm, `Clever.Flow.Validate.and_comm,
  `Clever.Flow.Validate.or_comm, `Clever.Flow.Validate.xor_comm,
  `Clever.Flow.Validate.eq_comm', `Clever.Flow.Validate.ne_comm',
  `Clever.Flow.Validate.addConst_sound, `Clever.Flow.Validate.add_reassoc,
  `Clever.Flow.Validate.add_exact, `Clever.Flow.Validate.mul_exact,
  `Clever.Flow.Validate.add_wraps, `Clever.Flow.Validate.mul_wraps,
  `Clever.Flow.Validate.add_split,
  `Clever.Flow.Validate.add_zero, `Clever.Flow.Validate.mul_bool,
  `Clever.Flow.Validate.meet_sound, `Clever.Flow.Validate.hull_sound,
  `Clever.Flow.Validate.binRng_hi_le,
  -- path facts: the order facts the walker decides comparisons from
  `Clever.Flow.Validate.cmpRel_complete, `Clever.Flow.Validate.holdsRelL_sound,
  `Clever.Flow.Validate.cmpSide_sound, `Clever.Flow.Validate.decideCmpL_sound,
  -- the semantics: fuel, outcomes without fuel, sequencing, branches
  `Clever.Flow.FlowSem.exec_mono, `Clever.Flow.FlowSem.exec_det, `Clever.Flow.FlowSem.Reach.det,
  `Clever.Flow.FlowSem.then_succ, `Clever.Flow.FlowSem.exec_append_le,
  `Clever.Flow.FlowSem.exec_append_ge, `Clever.Flow.FlowSem.exec_ite,
  `Clever.Flow.FlowSem.reach_ite, `Clever.Flow.FlowSem.reach_append,
  -- the walker's monad
  `Clever.Flow.Validate.ok_bind, `Clever.Flow.Validate.run_bind,
  -- the term graph: meaning, invariant, hash-consing
  `Clever.Flow.Validate.val_eq, `Clever.Flow.Validate.val_prefix,
  `Clever.Flow.Validate.nodeVal_prefix, `Clever.Flow.Validate.mk_spec,
  `Clever.Flow.Validate.node_spec, `Clever.Flow.Validate.immOf_spec,
  `Clever.Flow.Validate.srngOf_spec, `Clever.Flow.Validate.rangeOf_spec,
  `Clever.Flow.Validate.mkImm_spec, `Clever.Flow.Validate.PathOK.prefix,
  -- the term builder (value numbering, folding, rewrites)
  `Clever.Flow.Validate.rngOk_add, `Clever.Flow.Validate.binNode_spec,
  `Clever.Flow.Validate.binMul_spec, `Clever.Flow.Validate.binAdd_spec,
  `Clever.Flow.Validate.binTF_spec, `Clever.Flow.Validate.binT_spec,
  `Clever.Flow.Validate.unT_spec,
  -- a side of the walker against its run
  `Clever.Flow.Validate.SideRel.bind, `Clever.Flow.Validate.use_spec,
  `Clever.Flow.Validate.noteRng_spec, `Clever.Flow.Validate.bindR_spec,
  `Clever.Flow.Validate.decideCond_spec, `Clever.Flow.Validate.RO.noEscape,
  `Clever.Flow.Validate.exec1_spec, `Clever.Flow.Validate.opsDef_of_ne_err,
  `Clever.Flow.Validate.advanceF_spec, `Clever.Flow.Validate.advance_spec,
  `Clever.Flow.Validate.mapM_use_spec,
  -- both sides, the whole function
  `Clever.Flow.Validate.walk_spec, `Clever.Flow.Validate.params_spec,
  `Clever.Flow.Validate.checkFunc_sound_straight,
  -- joins: the path a run takes
  `Clever.Flow.Validate.val_setPick, `Clever.Flow.Validate.Fresh.setPick,
  `Clever.Flow.Validate.Inv.congr, `Clever.Flow.Validate.PathOK.congr,
  `Clever.Flow.Validate.SideRel.congr,
  -- what the walker keeps without a run (the arm of a branch the run does not take)
  `Clever.Flow.Validate.mk_grown, `Clever.Flow.Validate.binNode_ip,
  `Clever.Flow.Validate.binMul_ip, `Clever.Flow.Validate.binAdd_ip,
  `Clever.Flow.Validate.binTF_ip, `Clever.Flow.Validate.binT_ip, `Clever.Flow.Validate.unT_ip,
  `Clever.Flow.Validate.use_ip, `Clever.Flow.Validate.exec1_ip,
  -- branch conditions and joins
  `Clever.Flow.Validate.assumeCond_spec, `Clever.Flow.Validate.ok_forIn_pure,
  `Clever.Flow.Validate.ok_forIn_inv, `Clever.Flow.Validate.join_erase,
  `Clever.Flow.Validate.mapM_opnd_bound, `Clever.Flow.Validate.joinSide_spec,
  -- branches: a side follows the branches it decides
  `Clever.Flow.Validate.RO.showTerm, `Clever.Flow.Validate.exec1_frame,
  `Clever.Flow.Validate.reach_step, `Clever.Flow.Validate.advanceF_br,
  -- branches: the arm the run skips keeps the invariants, the arm it takes relates both runs,
  -- the join on the path it took, and the whole function
  `Clever.Flow.Validate.advanceF_ip, `Clever.Flow.Validate.advance_ip,
  `Clever.Flow.Validate.mapM_use_ip, `Clever.Flow.Validate.eraseStep_keep,
  `Clever.Flow.Validate.foldl_eraseStep_keep, `Clever.Flow.Validate.joinSide_frame,
  `Clever.Flow.Validate.fresh_spec, `Clever.Flow.Validate.joinPaths_ip,
  `Clever.Flow.Validate.walk_ip, `Clever.Flow.Validate.TySide.congr,
  `Clever.Flow.Validate.reach_ite_split, `Clever.Flow.Validate.reach_ite_join,
  `Clever.Flow.Validate.outMatch_stops, `Clever.Flow.Validate.reach_nil,
  `Clever.Flow.Validate.reach_nil', `Clever.Flow.Validate.reach_ret,
  `Clever.Flow.Validate.reach_trap, `Clever.Flow.Validate.advance_br,
  `Clever.Flow.Validate.SideRel.of_joined, `Clever.Flow.Validate.PathOK.of_fields,
  `Clever.Flow.Validate.Agrees.prefix, `Clever.Flow.Validate.Agrees.trans,
  `Clever.Flow.Validate.Agrees.setPick, `Clever.Flow.Validate.Agrees.refl,
  `Clever.Flow.Validate.join_live, `Clever.Flow.Validate.walk_br,
  `Clever.Flow.Validate.params_ip, `Clever.Flow.Validate.checkFunc_sound,
  -- the other lemmas of the walker's proof (`ValidateSem.lean`, `ValidateSound.lean`)
  `Clever.Flow.Validate.ok_pure, `Clever.Flow.Validate.not_ok_throw,
  `Clever.Flow.Validate.ok_get, `Clever.Flow.Validate.ok_read, `Clever.Flow.Validate.ok_set,
  `Clever.Flow.Validate.ok_modify, `Clever.Flow.Validate.ok_modifyGet,
  `Clever.Flow.Validate.ok_ite, `Clever.Flow.Validate.Prefix.refl,
  `Clever.Flow.Validate.Prefix.trans, `Clever.Flow.Validate.Prefix.push,
  `Clever.Flow.Validate.Inv.lt, `Clever.Flow.Validate.Inv.val_eq,
  `Clever.Flow.Validate.getElem?_push_size, `Clever.Flow.Validate.getElem?_push_lt,
  `Clever.Flow.Validate.getElem!_some, `Clever.Flow.Validate.rngOk_of_lt,
  `Clever.Flow.Validate.cmp_le_one, `Clever.Flow.Validate.Rng.mem_exact_iff,
  `Clever.Flow.Validate.Made.refl, `Clever.Flow.Validate.Made.trans,
  `Clever.Flow.Validate.binOp_eq_of_beq, `Clever.Flow.Validate.w_eq_of_beq,
  `Clever.Flow.Validate.binNat_comm, `Clever.Flow.Validate.SideRel.prefix,
  `Clever.Flow.Validate.treeMap_getElem?_insert, `Clever.Flow.Validate.PathOK.bind,
  `Clever.Flow.Validate.not_ok_throw_bind, `Clever.Flow.Validate.unNat_lt,
  `Clever.Flow.Validate.trunc_mem, `Clever.Flow.Validate.full_mem,
  `Clever.Flow.Validate.unFold_eq, `Clever.Flow.Validate.opTy_tyVal,
  `Clever.Flow.Validate.opTy_lt, `Clever.Flow.Validate.TyEnv.set,
  `Clever.Flow.Validate.modulus_le, `Clever.Flow.Validate.RO.node, `Clever.Flow.Validate.RO.bind,
  `Clever.Flow.Validate.RO.pure, `Clever.Flow.Validate.RO.throw,
  `Clever.Flow.Validate.RO.regionOf, `Clever.Flow.Validate.RO.regionPtr,
  `Clever.Flow.Validate.RO.forIn, `Clever.Flow.Validate.stepped_bindR,
  `Clever.Flow.Validate.stepped_bind, `Clever.Flow.Validate.Made.prefix_val,
  `Clever.Flow.Validate.Made.then, `Clever.Flow.Validate.use_then,
  `Clever.Flow.Validate.step_spec, `Clever.Flow.Validate.Stepped.refl,
  `Clever.Flow.Validate.Stepped.trans, `Clever.Flow.Validate.Stepped.same,
  `Clever.Flow.Validate.isLocal_of_scalar, `Clever.Flow.Validate.scalar_not_ite,
  `Clever.Flow.Validate.scalar_not_brIf, `Clever.Flow.Validate.trapReason_eq_of_beq,
  `Clever.Flow.Validate.w_eq_of_beq', `Clever.Flow.Validate.w_beq_self,
  `Clever.Flow.Validate.PathOK.empty, `Clever.Flow.Validate.rngOfTy_mem,
  `Clever.Flow.Validate.except_throw_bind, `Clever.Flow.Validate.except_throw_ne_ok,
  `Clever.Flow.Validate.inv_empty, `Clever.Flow.Validate.SideRel.loose,
  `Clever.Flow.Validate.tyEnv_foldl, `Clever.Flow.Validate.allTy_mem,
  `Clever.Flow.Validate.Fresh.mono, `Clever.Flow.Validate.Grown.refl,
  `Clever.Flow.Validate.Grown.trans, `Clever.Flow.Validate.Grown.same,
  `Clever.Flow.Validate.mkImm_grown, `Clever.Flow.Validate.RO.srngOf,
  `Clever.Flow.Validate.RO.rangeOf, `Clever.Flow.Validate.RO.immOf,
  `Clever.Flow.Validate.binRng_cmp_hi, `Clever.Flow.Validate.TySide.prefix,
  `Clever.Flow.Validate.TySide.bind, `Clever.Flow.Validate.TySide.of_rel,
  `Clever.Flow.Validate.RO.decideCond, `Clever.Flow.Validate.noteRng_ro,
  `Clever.Flow.Validate.bindR_ro, `Clever.Flow.Validate.stepped_ip,
  `Clever.Flow.Validate.PathOK.addRel, `Clever.Flow.Validate.refineRng_noncmp,
  `Clever.Flow.Validate.treeMap_getElem?_erase, `Clever.Flow.Validate.tyVal_zero,
  `Clever.Flow.Validate.JoinedAs.prefix, `Clever.Flow.Validate.tyOf_spec,
  `Clever.Flow.Validate.eraseStep_fields, `Clever.Flow.Validate.foldl_eraseStep_fields,
  `Clever.Flow.Validate.BrL.append, `Clever.Flow.Validate.allTy_append,
  `Clever.Flow.Validate.writesOf_append, `Clever.Flow.Validate.RO.mapM,
  `Clever.Flow.Validate.note_spec, `Clever.Flow.Validate.Stepped.grow,
  `Clever.Flow.Validate.Stepped.keep, `Clever.Flow.Validate.writes_arm,
  `Clever.Flow.Validate.brI_cases, `Clever.Flow.Validate.RO.mutWrites,
  `Clever.Flow.Validate.RO.eqTerms, `Clever.Flow.Validate.RO.worldDiff,
  `Clever.Flow.Validate.SideOk.prefix, `Clever.Flow.Validate.SideRel.of_vals,
  `Clever.Flow.Validate.TySide.of_vals,
  -- blocks, branches out, assumptions, removed guards: the semantics
  `Clever.Flow.FlowSem.exec_succ_block, `Clever.Flow.FlowSem.reach_block,
  `Clever.Flow.FlowSem.reach_br, `Clever.Flow.FlowSem.reach_brIf,
  `Clever.Flow.FlowSem.reach_assume, `Clever.Flow.FlowSem.dropG_append,
  `Clever.Flow.FlowSem.dropGI_none, `Clever.Flow.FlowSem.dropG_none,
  `Clever.Flow.FlowSem.dropGuards_nil, `Clever.Flow.FlowSem.reach_deadGuard,
  `Clever.Flow.FlowSem.Refines.trans,
  -- blocks, branches out, assumptions, removed guards: the walker (exits kept, the fragment,
  -- `advance`, the recorded exits, the run-free and the run invariants, ghost code, the whole
  -- function)
  `Clever.Flow.Validate.XK.of_ro, `Clever.Flow.Validate.XK.bind,
  `Clever.Flow.Validate.XK.pure, `Clever.Flow.Validate.XK.throw, `Clever.Flow.Validate.XK.get,
  `Clever.Flow.Validate.XK.read, `Clever.Flow.Validate.XK.modify,
  `Clever.Flow.Validate.XK.modifyGet, `Clever.Flow.Validate.XK.ite,
  `Clever.Flow.Validate.XK.forIn, `Clever.Flow.Validate.XK.mapM, `Clever.Flow.Validate.XK.mkN,
  `Clever.Flow.Validate.XK.fresh, `Clever.Flow.Validate.XK.step,
  `Clever.Flow.Validate.XK.noteRng, `Clever.Flow.Validate.XK.note,
  `Clever.Flow.Validate.XK.mkImm, `Clever.Flow.Validate.XK.opnd, `Clever.Flow.Validate.XK.use,
  `Clever.Flow.Validate.XK.binNode, `Clever.Flow.Validate.XK.binMul,
  `Clever.Flow.Validate.XK.binAdd, `Clever.Flow.Validate.XK.binTF,
  `Clever.Flow.Validate.XK.binT, `Clever.Flow.Validate.XK.unT, `Clever.Flow.Validate.XK.bindR,
  `Clever.Flow.Validate.XK.tyOf, `Clever.Flow.Validate.XK.add64,
  `Clever.Flow.Validate.XK.addrT, `Clever.Flow.Validate.XK.mkPtr,
  `Clever.Flow.Validate.XK.addrR, `Clever.Flow.Validate.XK.memK,
  `Clever.Flow.Validate.XK.writeOf, `Clever.Flow.Validate.XK.loadFound,
  `Clever.Flow.Validate.XK.loadGo, `Clever.Flow.Validate.XK.loadState,
  `Clever.Flow.Validate.XK.loadReg, `Clever.Flow.Validate.XK.copyOp,
  `Clever.Flow.Validate.XK.exec1, `Clever.Flow.Validate.XK.assumeCond,
  `Clever.Flow.Validate.XK.advanceF, `Clever.Flow.Validate.XK.advance,
  `Clever.Flow.Validate.XK.joinSide, `Clever.Flow.Validate.XK.joinPaths,
  `Clever.Flow.Validate.XK.checkLoopRel, `Clever.Flow.Validate.XK.callRegions,
  `Clever.Flow.Validate.CfL.append, `Clever.Flow.Validate.cfI_cases,
  `Clever.Flow.Validate.guardSite_ite, `Clever.Flow.Validate.writes_brIf,
  `Clever.Flow.Validate.AdvIP.stop, `Clever.Flow.Validate.AdvIP.pre,
  `Clever.Flow.Validate.iteDecide_ip, `Clever.Flow.Validate.advanceF_cfip,
  `Clever.Flow.Validate.dropGI_keep, `Clever.Flow.Validate.dropG_cons,
  `Clever.Flow.Validate.dropG_ite_arm, `Clever.Flow.Validate.AdvRun.stop,
  `Clever.Flow.Validate.AdvRun.pre, `Clever.Flow.Validate.iteDecide_run,
  `Clever.Flow.Validate.advanceF_cf, `Clever.Flow.Validate.ex_of_exits,
  `Clever.Flow.Validate.addExit_spec, `Clever.Flow.Validate.takeExits_spec,
  `Clever.Flow.Validate.restore_spec, `Clever.Flow.Validate.Frame.refl,
  `Clever.Flow.Validate.Frame.trans, `Clever.Flow.Validate.ExitsOK.same,
  `Clever.Flow.Validate.ExitsOK.trans, `Clever.Flow.Validate.IPres.cont,
  `Clever.Flow.Validate.IPres.stop, `Clever.Flow.Validate.advance_cfip,
  `Clever.Flow.Validate.advance_cf, `Clever.Flow.Validate.blockBoth_cfip,
  `Clever.Flow.Validate.removedGuard_spec, `Clever.Flow.Validate.ok_linstep,
  `Clever.Flow.Validate.ok_oassume, `Clever.Flow.Validate.ExitsOK.mono,
  `Clever.Flow.Validate.Frame.of_vals, `Clever.Flow.Validate.eraseVals_get,
  `Clever.Flow.Validate.eraseVals_fields, `Clever.Flow.Validate.SideOk.of_fields,
  `Clever.Flow.Validate.writes_tail, `Clever.Flow.Validate.writes_ite_t,
  `Clever.Flow.Validate.writes_ite_e, `Clever.Flow.Validate.writes_block,
  `Clever.Flow.Validate.ExitsOK.addExit, `Clever.Flow.Validate.eraseVals_ok,
  `Clever.Flow.Validate.eraseVals_frame, `Clever.Flow.Validate.walk_cfip_step,
  `Clever.Flow.Validate.walk_cfip, `Clever.Flow.Validate.dropGI_ghost,
  `Clever.Flow.Validate.dropG_ghost, `Clever.Flow.Validate.state_set_get,
  `Clever.Flow.Validate.ghost_exec, `Clever.Flow.Validate.After.prefix,
  `Clever.Flow.Validate.After.congr, `Clever.Flow.Validate.After.sideOk,
  `Clever.Flow.Validate.joinPaths_some, `Clever.Flow.Validate.outEq_br,
  `Clever.Flow.Validate.outEq_next, `Clever.Flow.Validate.blockBoth_cf,
  `Clever.Flow.Validate.ksOf_one, `Clever.Flow.Validate.dropG_one,
  `Clever.Flow.Validate.dropGI_dead, `Clever.Flow.Validate.reach_err,
  `Clever.Flow.Validate.walk_cf_step, `Clever.Flow.Validate.walk_cf,
  `Clever.Flow.Validate.hashSet_foldl_contains, `Clever.Flow.Validate.ksOf_zero_eq,
  `Clever.Flow.Validate.reach_ks, `Clever.Flow.Validate.checkFunc_sound_cf,
  `Clever.Flow.Validate.checkFunc_sound_lin, `Clever.Flow.Validate.checkFunc_sound_blocks,
  -- loops: the semantics of iterations, and runs change only what they write
  `Clever.Flow.FlowSem.exec_succ_loop, `Clever.Flow.FlowSem.LoopRuns.ne_err,
  `Clever.Flow.FlowSem.reach_loop, `Clever.Flow.Validate.exec_frame,
  -- loops: multi-round narrowing and `Inst.loop` refinement wired into `walk_cfip`/`walk_cf`
  `Clever.Flow.Validate.val_setLval, `Clever.Flow.Validate.Fresh.setLval,
  `Clever.Flow.Validate.rngOfTy_zero, `Clever.Flow.Validate.tyLval_default,
  `Clever.Flow.Validate.TyLval.of_lval, `Clever.Flow.Validate.TyLval.setLval,
  `Clever.Flow.Validate.Agrees.setLval, `Clever.Flow.Validate.ok_forIn_mem_inv,
  `Clever.Flow.Validate.writes_loop, `Clever.Flow.Validate.writesOfI_dropGI,
  `Clever.Flow.Validate.writesOf_dropG, `Clever.Flow.Validate.memWritesI_cfI,
  `Clever.Flow.Validate.memWritesL_cfL, `Clever.Flow.Validate.memWrites_cfL,
  `Clever.Flow.Validate.mem_dedup_aux, `Clever.Flow.Validate.mem_dedup,
  `Clever.Flow.Validate.mem_setOf, `Clever.Flow.Validate.mutWrites_spec,
  `Clever.Flow.Validate.filter_false_nil, `Clever.Flow.Validate.treeMap_contains_empty,
  `Clever.Flow.Validate.checkLoopRel_empty_spec, `Clever.Flow.Validate.for_backs_checkLoopRel_spec,
  `Clever.Flow.Validate.loopHead_spec, `Clever.Flow.Validate.ok_if_unit,
  `Clever.Flow.Validate.ok_if_split, `Clever.Flow.Validate.loopRound_cfip,
  `Clever.Flow.Validate.loopBoth_cfip, `Clever.Flow.Validate.exec_dom_mono,
  `Clever.Flow.Validate.loopRuns_ne_br, `Clever.Flow.Validate.loopRound_cf,
  `Clever.Flow.Validate.loopBoth_cf,
  -- memory, regions, cell cache, direct calls, and inlining replay (`ValidateMemSem.lean`)
  `Clever.Flow.MemSem.pow_256_eq_modulus, `Clever.Flow.MemSem.readLE_lt,
  `Clever.Flow.MemSem.loadW_lt, `Clever.Flow.MemSem.readLE_zero,
  `Clever.Flow.MemSem.loadW_zeroBytes, `Clever.Flow.MemSem.readLE_congr,
  `Clever.Flow.MemSem.loadW_congr, `Clever.Flow.MemSem.writeLE_outside,
  `Clever.Flow.MemSem.uint8_toNat_ofNat_mod, `Clever.Flow.MemSem.readLE_writeLE_same,
  `Clever.Flow.MemSem.loadW_storeW_same, `Clever.Flow.MemSem.loadW_storeW_w1_w8,
  `Clever.Flow.MemSem.loadW_storeW_compat, `Clever.Flow.MemSem.storeW_outside,
  `Clever.Flow.MemSem.loadW_storeW_disj, `Clever.Flow.MemSem.loadW_fillBytes_disj,
  `Clever.Flow.MemSem.loadW_fillBytes_zero, `Clever.Flow.MemSem.loadW_copyBytes_disj,
  `Clever.Flow.MemSem.fillBytes_zero_eq, `Clever.Flow.MemSem.storeW_zero_above,
  `Clever.Flow.MemSem.fillBytes_zero_above, `Clever.Flow.MemSem.copyBytes_zero_above,
  `Clever.Flow.MemSem.regAddr_ge, `Clever.Flow.MemSem.regAddr_lt,
  `Clever.Flow.MemSem.regLoc_regAddr, `Clever.Flow.MemSem.RegMem.wf_zero,
  `Clever.Flow.MemSem.exec_mono, `Clever.Flow.MemSem.exec_det,
  `Clever.Flow.MemSem.Reach.det, `Clever.Flow.MemSem.then_succ,
  `Clever.Flow.MemSem.exec_append_le, `Clever.Flow.MemSem.exec_append_ge,
  `Clever.Flow.MemSem.reach_ite, `Clever.Flow.MemSem.reach_append,
  `Clever.Flow.MemSem.reach_block, `Clever.Flow.MemSem.reach_br,
  `Clever.Flow.MemSem.reach_brIf, `Clever.Flow.MemSem.reach_assume,
  `Clever.Flow.MemSem.reach_deadGuard, `Clever.Flow.MemSem.Refines.trans,
  `Clever.Flow.MemSem.execMod_mono, `Clever.Flow.MemSem.RefinesMod.trans,
  `Clever.Flow.MemSem.treeMap_getElem?_insert_nat, `Clever.Flow.MemSem.treeMap_getElem?_erase_nat,
  `Clever.Flow.MemSem.memLoad_reg_eq, `Clever.Flow.MemSem.memStore_reg_eq,
  `Clever.Flow.MemSem.memSet_reg_eq, `Clever.Flow.MemSem.memLoad_data_eq,
  `Clever.Flow.MemSem.hoist_memset_equiv, `Clever.Flow.MemSem.regCacheOK_zero,
  `Clever.Flow.MemSem.regCacheOK_load_cell, `Clever.Flow.MemSem.regCacheOK_load_clean,
  `Clever.Flow.MemSem.dropCells_spec, `Clever.Flow.MemSem.regCacheOK_store,
  `Clever.Flow.MemSem.regCacheOK_memset_zero, `Clever.Flow.MemSem.regCacheOK_write_uncovered,
  `Clever.Flow.MemSem.regCacheOK_head_cell, `Clever.Flow.MemSem.loop_keeps_cell,
  `Clever.Flow.MemSem.hashSet_foldl_contains, `Clever.Flow.MemSem.mem_dedup,
  `Clever.Flow.MemSem.string_append_left_inj, `Clever.Flow.MemSem.prefix_label_inj,
  `Clever.Flow.MemSem.execMod_append_ge, `Clever.Flow.MemSem.mapSitesV_execMod,
  `Clever.Flow.MemSem.SameOutside.refl, `Clever.Flow.MemSem.SameOutside.trans,
  `Clever.Flow.MemSem.renameCopy_execMod, `Clever.Flow.MemSem.thenKMod_succ,
  `Clever.Flow.MemSem.execMod_append_le, `Clever.Flow.MemSem.AgreeOn.refl,
  `Clever.Flow.MemSem.AgreeOn.symm, `Clever.Flow.MemSem.AgreeOn.trans,
  `Clever.Flow.MemSem.AgreeOn.mono, `Clever.Flow.MemSem.ModOutRel.mono,
  `Clever.Flow.MemSem.execMod_agreeOn, `Clever.Flow.MemSem.execMod_init,
  `Clever.Flow.MemSem.replayI_sim, `Clever.Flow.MemSem.replayL_sim,
  `Clever.Flow.MemSem.expandInlined_refinesMod,
  -- the bounds of primitive results the validator, the optimizer and the linear engine use
  `Clever.Prim.Bounds.resultMax_sound, `Clever.Prim.Bounds.ctz_le,
  `Clever.Prim.Bounds.clz_le, `Clever.Prim.Bounds.evalCompress_count_le,
  `Clever.Prim.Bounds.laneMask_lt]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `c`, or `none` if `c` is not a theorem of `env`. -/
def axiomsOf (env : Environment) (c : Name) : IO (Option (List Name)) := do
  let some (.thmInfo _) := env.find? c | return none
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return some axs.toList

/-- Check every required theorem; the report lines and whether all passed. -/
def audit (env : Environment) : IO (List String × Bool) := do
  let mut lines : List String := []
  let mut ok := true
  for c in required do
    match ← axiomsOf env c with
    | none => lines := lines ++ [s!"  MISSING theorem {c}"]; ok := false
    | some axs =>
      let extra := axs.filter (!allowed.contains ·)
      if extra.isEmpty then lines := lines ++ [s!"  {c}: {axs}"]
      else
        lines := lines ++ [s!"  {c}: EXTRA AXIOMS {extra}"]
        ok := false
  return (lines ++ [s!"{required.length} theorems"], ok)

-- at elaboration: fail if a theorem is missing or uses another axiom
open Elab Command in
run_cmd do
  let (lines, ok) ← audit (← getEnv)
  logInfo (String.intercalate "\n" lines)
  unless ok do throwError "validate_audit: a theorem is missing or uses a non-standard axiom"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.ValidateProofs },
    { module := `Clever.Flow.ValidateSound }, { module := `Clever.Flow.ValidateMemSem },
    { module := `Clever.Prim.BoundsProofs }] {}
    (trustLevel := 0)
  let (lines, ok) ← audit env
  for l in lines do IO.println l
  return if ok then 0 else 1
