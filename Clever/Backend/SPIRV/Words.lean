/-! SPIR-V 1.5 core instructions and the inline ray-query extension used by the shader backend.
Opcode values are from the Khronos SPIR-V unified grammar. -/
namespace Clever.Backend.SPIRV

inductive Op where
  | Name | MemberName | Extension | ExtInstImport | ExtInst
  | MemoryModel | EntryPoint | ExecutionMode | Capability | TypeVoid
  | TypeBool | TypeInt | TypeFloat | TypeVector | TypeImage
  | TypeSampler | TypeSampledImage | TypeArray | TypeStruct | TypePointer
  | TypeFunction | ConstantTrue | ConstantFalse | Constant | ConstantNull | SpecConstant
  | Function | FunctionParameter | FunctionEnd | FunctionCall | Variable
  | Load | Store | AccessChain | Decorate | MemberDecorate
  | VectorShuffle | CompositeConstruct | CompositeExtract | SampledImage | ImageSampleImplicitLod
  | ImageSampleExplicitLod | ImageFetch | ConvertFToU | ConvertFToS | ConvertSToF
  | ConvertUToF | Bitcast | FNegate | IAdd | FAdd
  | ISub | FSub | IMul | FMul | FDiv
  | VectorTimesScalar | Dot | LogicalEqual | LogicalNotEqual | LogicalNot
  | IEqual | INotEqual | UGreaterThan | SGreaterThan | UGreaterThanEqual
  | SGreaterThanEqual | ULessThan | SLessThan | ULessThanEqual | SLessThanEqual
  | FOrdEqual | FUnordNotEqual | FOrdLessThan | FOrdGreaterThan | FOrdLessThanEqual
  | FOrdGreaterThanEqual | ShiftRightLogical | ShiftLeftLogical | BitwiseOr | BitwiseXor
  | BitwiseAnd | DPdx | DPdy | Fwidth | ControlBarrier
  | Phi | LoopMerge | SelectionMerge | Label | Branch
  | BranchConditional | Return | ReturnValue | GroupNonUniformShuffle | TypeRayQueryKHR
  | RayQueryInitializeKHR | RayQueryProceedKHR | RayQueryGetIntersectionTypeKHR | TypeAccelerationStructureKHR | RayQueryGetIntersectionTKHR
  | RayQueryGetIntersectionInstanceIdKHR | RayQueryGetIntersectionPrimitiveIndexKHR | RayQueryGetIntersectionBarycentricsKHR
  | TypeMatrix | TypeRuntimeArray | VectorTimesMatrix | MatrixTimesVector | RayQueryTerminateKHR
  | RayQueryConfirmIntersectionKHR | RayQueryGetIntersectionInstanceCustomIndexKHR | RayQueryGetIntersectionFrontFaceKHR
  | RayQueryGetIntersectionObjectToWorldKHR | RayQueryGetIntersectionWorldToObjectKHR | AtomicIAdd
  | LogicalAnd | Select | CopyLogical
  deriving BEq, Inhabited

def Op.code : Op → Nat
  | .Name => 5
  | .MemberName => 6
  | .Extension => 10
  | .ExtInstImport => 11
  | .ExtInst => 12
  | .MemoryModel => 14
  | .EntryPoint => 15
  | .ExecutionMode => 16
  | .Capability => 17
  | .TypeVoid => 19
  | .TypeBool => 20
  | .TypeInt => 21
  | .TypeFloat => 22
  | .TypeVector => 23
  | .TypeImage => 25
  | .TypeSampler => 26
  | .TypeSampledImage => 27
  | .TypeArray => 28
  | .TypeStruct => 30
  | .TypePointer => 32
  | .TypeFunction => 33
  | .ConstantTrue => 41
  | .ConstantFalse => 42
  | .Constant => 43
  | .ConstantNull => 46
  | .SpecConstant => 50
  | .Function => 54
  | .FunctionParameter => 55
  | .FunctionEnd => 56
  | .FunctionCall => 57
  | .Variable => 59
  | .Load => 61
  | .Store => 62
  | .AccessChain => 65
  | .Decorate => 71
  | .MemberDecorate => 72
  | .VectorShuffle => 79
  | .CompositeConstruct => 80
  | .CompositeExtract => 81
  | .SampledImage => 86
  | .ImageSampleImplicitLod => 87
  | .ImageSampleExplicitLod => 88
  | .ImageFetch => 95
  | .ConvertFToU => 109
  | .ConvertFToS => 110
  | .ConvertSToF => 111
  | .ConvertUToF => 112
  | .Bitcast => 124
  | .FNegate => 127
  | .IAdd => 128
  | .FAdd => 129
  | .ISub => 130
  | .FSub => 131
  | .IMul => 132
  | .FMul => 133
  | .FDiv => 136
  | .VectorTimesScalar => 142
  | .Dot => 148
  | .LogicalEqual => 164
  | .LogicalNotEqual => 165
  | .LogicalAnd => 167
  | .LogicalNot => 168
  | .Select => 169
  | .IEqual => 170
  | .INotEqual => 171
  | .UGreaterThan => 172
  | .SGreaterThan => 173
  | .UGreaterThanEqual => 174
  | .SGreaterThanEqual => 175
  | .ULessThan => 176
  | .SLessThan => 177
  | .ULessThanEqual => 178
  | .SLessThanEqual => 179
  | .FOrdEqual => 180
  | .FUnordNotEqual => 183
  | .FOrdLessThan => 184
  | .FOrdGreaterThan => 186
  | .FOrdLessThanEqual => 188
  | .FOrdGreaterThanEqual => 190
  | .ShiftRightLogical => 194
  | .ShiftLeftLogical => 196
  | .BitwiseOr => 197
  | .BitwiseXor => 198
  | .BitwiseAnd => 199
  | .DPdx => 207
  | .DPdy => 208
  | .Fwidth => 209
  | .ControlBarrier => 224
  | .Phi => 245
  | .LoopMerge => 246
  | .SelectionMerge => 247
  | .Label => 248
  | .Branch => 249
  | .BranchConditional => 250
  | .Return => 253
  | .ReturnValue => 254
  | .GroupNonUniformShuffle => 345
  | .CopyLogical => 400
  | .AtomicIAdd => 234
  | .TypeRayQueryKHR => 4472
  | .RayQueryInitializeKHR => 4473
  | .RayQueryProceedKHR => 4477
  | .RayQueryGetIntersectionTypeKHR => 4479
  | .TypeAccelerationStructureKHR => 5341
  | .RayQueryGetIntersectionTKHR => 6018
  | .RayQueryGetIntersectionInstanceIdKHR => 6020
  | .RayQueryGetIntersectionPrimitiveIndexKHR => 6023
  | .RayQueryGetIntersectionBarycentricsKHR => 6024
  | .TypeMatrix => 24
  | .TypeRuntimeArray => 29
  | .VectorTimesMatrix => 144
  | .MatrixTimesVector => 145
  | .RayQueryTerminateKHR => 4474
  | .RayQueryConfirmIntersectionKHR => 4476
  | .RayQueryGetIntersectionInstanceCustomIndexKHR => 6019
  | .RayQueryGetIntersectionFrontFaceKHR => 6025
  | .RayQueryGetIntersectionObjectToWorldKHR => 6031
  | .RayQueryGetIntersectionWorldToObjectKHR => 6032

def instruction (op : Op) (operands : List Nat) : Array Nat :=
  (((operands.length + 1) * 65536 + op.code) :: operands).toArray

def stringWords (s : String) : List Nat := Id.run do
  let mut words := #[]
  let mut acc := 0
  let mut shift := 0
  for b in s.toUTF8 do
    acc := acc + (b.toNat <<< shift)
    shift := shift + 8
    if shift == 32 then
      words := words.push acc
      acc := 0
      shift := 0
  return (words.push acc).toList

def encode (words : Array Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (words.size * 4)
  for w in words do
    for shift in [0, 8, 16, 24] do out := out.push ((w >>> shift).toUInt8)
  return out

end Clever.Backend.SPIRV
