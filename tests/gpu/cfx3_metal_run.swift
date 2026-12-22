// Runs `cfx3_hwrt_runtime.clvr` on a ray-tracing Metal device and checks every ray against
// the analytic answer. Resources are bound only through the reflection manifest, as a host
// abstraction layer would: binding indices, kinds, the texture-table encoding and the hidden
// element-count buffer all come from the JSON.
// Usage: cfx3_metal_run SHADER.metal MANIFEST.json
import Foundation
import Metal

func fail(_ message: String) -> Never {
  FileHandle.standardError.write((message + "\n").data(using: .utf8)!)
  exit(1)
}

let args = CommandLine.arguments
guard args.count == 3 else { fail("usage: cfx3_metal_run SHADER.metal MANIFEST.json") }
// Exit status 2: no usable device, which the test suite reports as a skip.
func unavailable(_ message: String) -> Never {
  FileHandle.standardError.write((message + "\n").data(using: .utf8)!)
  exit(2)
}
guard let device = MTLCreateSystemDefaultDevice() else { unavailable("no Metal device") }
guard device.supportsRaytracing, device.supportsFamily(.metal3) else { unavailable("\(device.name) lacks Metal 3 ray tracing") }

let source = try String(contentsOfFile: args[1], encoding: .utf8)
let manifest = try JSONSerialization.jsonObject(with: Data(contentsOf: URL(fileURLWithPath: args[2]))) as! [String: Any]
let entry = (manifest["entryPoints"] as! [[String: Any]])[0]
let bindings = entry["bindings"] as! [[String: Any]]
let table = manifest["textureTable"] as! [String: Any]
guard table["encoding"] as? String == "MTLResourceID", table["entryBytes"] as? Int == MemoryLayout<MTLResourceID>.size,
      manifest["requiresInstanceMotion"] as? Bool == true
else { fail("unexpected manifest capabilities \(manifest)") }

let library = try device.makeLibrary(source: source, options: nil)
let pipeline = try device.makeComputePipelineState(function: library.makeFunction(name: entry["name"] as! String)!)
let queue = device.makeCommandQueue()!

func buffer<T>(_ values: [T]) -> MTLBuffer {
  values.withUnsafeBytes { device.makeBuffer(bytes: $0.baseAddress!, length: max($0.count, 4), options: .storageModeShared)! }
}

func build(_ descriptor: MTLAccelerationStructureDescriptor) -> MTLAccelerationStructure {
  let sizes = device.accelerationStructureSizes(descriptor: descriptor)
  let structure = device.makeAccelerationStructure(size: sizes.accelerationStructureSize)!
  let scratch = device.makeBuffer(length: max(sizes.buildScratchBufferSize, 16), options: .storageModePrivate)!
  let commands = queue.makeCommandBuffer()!
  let encoder = commands.makeAccelerationStructureCommandEncoder()!
  encoder.build(accelerationStructure: structure, descriptor: descriptor, scratchBuffer: scratch, scratchBufferOffset: 0)
  encoder.endEncoding()
  commands.commit()
  commands.waitUntilCompleted()
  return structure
}

// A unit quad in the z = 0 plane, x and y in [-1, 1].
let vertices: [Float] = [-1, -1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0]
let indices: [UInt32] = [0, 1, 2, 0, 2, 3]
func quad(opaque: Bool) -> MTLAccelerationStructure {
  let geometry = MTLAccelerationStructureTriangleGeometryDescriptor()
  geometry.vertexBuffer = buffer(vertices)
  geometry.vertexStride = 12
  geometry.indexBuffer = buffer(indices)
  geometry.indexType = .uint32
  geometry.triangleCount = 2
  geometry.opaque = opaque
  let descriptor = MTLPrimitiveAccelerationStructureDescriptor()
  descriptor.geometryDescriptors = [geometry]
  return build(descriptor)
}
let opaqueQuad = quad(opaque: true)
let foliageQuad = quad(opaque: false)

func transform(scaleX: Float, translate t: SIMD3<Float>) -> MTLPackedFloat4x3 {
  MTLPackedFloat4x3(columns: (MTLPackedFloat3Make(scaleX, 0, 0), MTLPackedFloat3Make(0, 1, 0),
                              MTLPackedFloat3Make(0, 0, 1), MTLPackedFloat3Make(t.x, t.y, t.z)))
}

// Static scene: user-ID instances with masks.
var wall = MTLAccelerationStructureUserIDInstanceDescriptor()
wall.transformationMatrix = transform(scaleX: 2, translate: [0, 0, 2])
wall.mask = 0x01
wall.accelerationStructureIndex = 0
wall.userID = 7
var leaves = MTLAccelerationStructureUserIDInstanceDescriptor()
leaves.transformationMatrix = transform(scaleX: 2, translate: [0, 0, 1])
leaves.mask = 0x02
leaves.accelerationStructureIndex = 1
leaves.userID = 9
var veil = MTLAccelerationStructureUserIDInstanceDescriptor()
veil.transformationMatrix = transform(scaleX: 2, translate: [0, 0, 0.5])
veil.mask = 0x04
veil.accelerationStructureIndex = 1
veil.userID = 11
let sceneDescriptor = MTLInstanceAccelerationStructureDescriptor()
sceneDescriptor.instanceDescriptorType = .userID
sceneDescriptor.instancedAccelerationStructures = [opaqueQuad, foliageQuad]
sceneDescriptor.instanceCount = 3
sceneDescriptor.instanceDescriptorBuffer = buffer([wall, leaves, veil])
let scene = build(sceneDescriptor)

// Moving scene: one instance with two motion keys over the time interval [0, 1].
var body = MTLAccelerationStructureMotionInstanceDescriptor()
body.mask = 0xff
body.accelerationStructureIndex = 0
body.userID = 5
body.motionTransformsStartIndex = 0
body.motionTransformsCount = 2
body.motionStartTime = 0
body.motionEndTime = 1
body.motionStartBorderMode = .clamp
body.motionEndBorderMode = .clamp
let movingDescriptor = MTLInstanceAccelerationStructureDescriptor()
movingDescriptor.instanceDescriptorType = .motion
movingDescriptor.instancedAccelerationStructures = [opaqueQuad]
movingDescriptor.instanceCount = 1
movingDescriptor.instanceDescriptorBuffer = buffer([body])
movingDescriptor.motionTransformBuffer = buffer([transform(scaleX: 1, translate: [-3, 0, 3]),
                                                 transform(scaleX: 1, translate: [3, 0, 3])])
movingDescriptor.motionTransformCount = 2
let moving = build(movingDescriptor)

// Texture 0: alpha 0 on its left half. Texture 1: one solid color.
func texture(width: Int, _ texels: [SIMD4<Float>]) -> MTLTexture {
  let d = MTLTextureDescriptor.texture2DDescriptor(pixelFormat: .rgba32Float, width: width, height: 1, mipmapped: false)
  d.usage = .shaderRead
  let t = device.makeTexture(descriptor: d)!
  texels.withUnsafeBytes { t.replace(region: MTLRegionMake2D(0, 0, width, 1), mipmapLevel: 0, withBytes: $0.baseAddress!, bytesPerRow: width * 16) }
  return t
}
let solid = SIMD4<Float>(0.25, 0.5, 0.75, 1)
let textures = [texture(width: 4, [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1]]), texture(width: 1, [solid])]
let samplerDescriptor = MTLSamplerDescriptor()
samplerDescriptor.minFilter = .nearest
samplerDescriptor.magFilter = .nearest
let sampler = device.makeSamplerState(descriptor: samplerDescriptor)!

struct Params { var time: Float; var cutoff: Float; var solid: UInt32; var pad: UInt32 }
struct Material { var tint: SIMD4<Float>; var texture: UInt32; var pad: (UInt32, UInt32, UInt32) = (0, 0, 0) }
struct Result { var masked, step, terminated, motion, world, color: SIMD4<Float> }
let rays = 64
var materials = (0..<8).map { _ in Material(tint: [1, 1, 1, 1], texture: 1) }
materials[7].texture = 0  // user ID 9 clamps to this entry
let structs = Dictionary(uniqueKeysWithValues: (manifest["structs"] as! [[String: Any]]).map { ($0["name"] as! String, $0["size"] as! Int) })
guard structs["Params"] == MemoryLayout<Params>.stride, structs["Material"] == MemoryLayout<Material>.stride,
      structs["Result"] == MemoryLayout<Result>.stride else { fail("record sizes differ from the manifest: \(structs)") }

let resources: [String: MTLBuffer] = [
  "params": buffer([Params(time: 0.5, cutoff: 0.5, solid: 5, pad: 0)]),
  "materials": buffer(materials),
  "textures": buffer(textures.map { $0.gpuResourceID }),
  "results": device.makeBuffer(length: rays * MemoryLayout<Result>.stride, options: .storageModeShared)!,
]
let counts: [String: Int] = ["materials": materials.count, "textures": textures.count, "results": rays]

let commands = queue.makeCommandBuffer()!
let encoder = commands.makeComputeCommandEncoder()!
encoder.setComputePipelineState(pipeline)
for b in bindings {
  let index = b["binding"] as! Int
  let name = b["name"] as! String
  switch b["kind"] as! String {
  case "acceleration_structure":
    encoder.setAccelerationStructure(name == "scene" ? scene : moving, bufferIndex: index)
  case "sampler":
    encoder.setSamplerState(sampler, index: index)
  case "texture_array":
    encoder.setBuffer(resources[name]!, offset: 0, index: index)  // the manifest's buffer namespace
  case "buffer" where b["hidden"] as? String == "elementCounts":
    let lengths = (b["lengthsOf"] as! [String]).map { UInt32(counts[$0]!) }
    encoder.setBuffer(buffer(lengths), offset: 0, index: index)
  case "buffer":
    encoder.setBuffer(resources[name]!, offset: 0, index: index)
  default:
    fail("unknown binding kind \(b)")
  }
}
for r in [opaqueQuad, foliageQuad] { encoder.useResource(r, usage: .read) }
for t in textures { encoder.useResource(t, usage: .read) }
let group = (entry["workgroupSize"] as! [Int])
encoder.dispatchThreads(MTLSizeMake(rays, 1, 1), threadsPerThreadgroup: MTLSizeMake(group[0], group[1], group[2]))
encoder.endEncoding()
commands.commit()
commands.waitUntilCompleted()
if let error = commands.error { fail("GPU error: \(error)") }

let results = resources["results"]!.contents().bindMemory(to: Result.self, capacity: rays)
var failures: [String] = []
func expect(_ ok: Bool, _ what: @autoclosure () -> String) { if !ok && failures.count < 20 { failures.append(what()) } }
func close(_ a: SIMD4<Float>, _ b: SIMD4<Float>) -> Bool { ((a - b) * (a - b)).sum() < 1e-6 }
var counted = (alphaRejected: 0, alphaAccepted: 0, motionHits: 0)
for i in 0..<rays {
  let r = results[i]
  let x = (Float(i) + 0.5) / 16 - 2
  expect(close(r.masked, [2, 7, 0, 9]), "ray \(i) masked \(r.masked)")
  // The opaque wall stays committed behind transparent leaves; covered leaves win at t = 1.
  let step: SIMD4<Float> = x < 0 ? [2, 7, 1, 1] : [1, 9, 1, 1]
  expect(close(r.step, step), "ray \(i) step \(r.step), expected \(step)")
  if x < 0 { counted.alphaRejected += 1 } else { counted.alphaAccepted += 1 }
  expect(close(r.terminated, [-1, -1, 1, -1]), "ray \(i) terminated \(r.terminated)")
  if abs(x) < 1 {
    counted.motionHits += 1
    expect(r.motion.x == 3 && r.motion.y == 5 && r.motion.z == -1 && (r.motion.w == 0 || r.motion.w == 1),
           "ray \(i) motion \(r.motion)")
    expect(close(r.world, [0, 0, 3, x]), "ray \(i) transforms \(r.world), expected pivot (0, 0, 3) and local x \(x)")
  } else {
    expect(close(r.motion, [-1, -1, -1, -1]) && close(r.world, [-1, -1, -1, -1]), "ray \(i) should miss the moving quad: \(r.motion)")
  }
  expect(close(r.color, solid), "ray \(i) texture table color \(r.color)")
}
let faces = Set((0..<rays).filter { abs((Float($0) + 0.5) / 16 - 2) < 1 }.map { results[$0].motion.w })
expect(faces.count == 1, "front-face flag differs between rays: \(faces)")
if !failures.isEmpty { fail("Metal hardware check failed on \(device.name):\n" + failures.joined(separator: "\n")) }
print("Metal \(device.name): \(rays) rays matched. Masks, user IDs, \(counted.alphaRejected) alpha-rejected and " +
      "\(counted.alphaAccepted) confirmed candidates, any-hit termination, \(counted.motionHits) motion hits at time 0.5 " +
      "and none at time 0, instance transforms, clamped table indices.")
