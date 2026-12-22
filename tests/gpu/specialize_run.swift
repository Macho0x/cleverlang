// Runs `count` (stages.py, `specialization`) unset and specialized: the atomic counter hands every
// thread a distinct ticket, and @specialize(3) selects what is stored.
// Usage: specialize_run SHADER.metal. Exit status 2: no Metal device.
import Metal

guard let device = MTLCreateSystemDefaultDevice() else { exit(2) }
let library = try device.makeLibrary(source: String(contentsOfFile: CommandLine.arguments[1], encoding: .utf8), options: nil)
let name = library.functionNames.first { $0.contains("count") }!
let queue = device.makeCommandQueue()!
for constant: UInt32? in [nil, 5] {
  let values = MTLFunctionConstantValues()
  if var v = constant { values.setConstantValue(&v, type: .uint, index: 3) }
  let pipeline = try device.makeComputePipelineState(function: library.makeFunction(name: name, constantValues: values))
  let total = device.makeBuffer(length: 4)!, out = device.makeBuffer(length: 4096 * 4)!
  let commands = queue.makeCommandBuffer()!, encoder = commands.makeComputeCommandEncoder()!
  encoder.setComputePipelineState(pipeline)
  encoder.setBuffer(total, offset: 0, index: 0)
  encoder.setBuffer(out, offset: 0, index: 1)
  encoder.dispatchThreads(MTLSize(width: 4096, height: 1, depth: 1), threadsPerThreadgroup: MTLSize(width: 64, height: 1, depth: 1))
  encoder.endEncoding()
  commands.commit()
  commands.waitUntilCompleted()
  let got = UnsafeBufferPointer(start: out.contents().assumingMemoryBound(to: UInt32.self), count: 4096)
  let mask = constant ?? 0xffff_ffff
  guard total.contents().load(as: UInt32.self) == 8192, got.sorted() == (0..<4096).map({ ($0 * 2) ^ mask }).sorted() else {
    print("wrong counter or constant", constant as Any); exit(1)
  }
}
