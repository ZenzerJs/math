import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan99 : common5443Scan 99=true := by decide +kernel
theorem c5443MaskScan101 : common5443Scan 101=true := by decide +kernel
theorem c5443MaskScan102 : common5443Scan 102=true := by decide +kernel
theorem c5443MaskScan105 : common5443Scan 105=true := by decide +kernel
theorem c5443MaskScan106 : common5443Scan 106=true := by decide +kernel
end B51ThreeCommon
