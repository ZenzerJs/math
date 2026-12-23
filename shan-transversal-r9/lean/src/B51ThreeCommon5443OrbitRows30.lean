import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan108 : common5443Scan 108=true := by decide +kernel
theorem c5443MaskScan113 : common5443Scan 113=true := by decide +kernel
theorem c5443MaskScan114 : common5443Scan 114=true := by decide +kernel
theorem c5443MaskScan116 : common5443Scan 116=true := by decide +kernel
theorem c5443MaskScan120 : common5443Scan 120=true := by decide +kernel
end B51ThreeCommon
