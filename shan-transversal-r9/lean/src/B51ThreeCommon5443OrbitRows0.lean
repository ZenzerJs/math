import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan15 : common5443Scan 15=true := by decide +kernel
theorem c5443MaskScan23 : common5443Scan 23=true := by decide +kernel
theorem c5443MaskScan27 : common5443Scan 27=true := by decide +kernel
theorem c5443MaskScan29 : common5443Scan 29=true := by decide +kernel
theorem c5443MaskScan30 : common5443Scan 30=true := by decide +kernel
end B51ThreeCommon
