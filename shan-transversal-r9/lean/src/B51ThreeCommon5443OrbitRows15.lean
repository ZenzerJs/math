import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan71 : common5443Scan 71=true := by decide +kernel
theorem c5443MaskScan75 : common5443Scan 75=true := by decide +kernel
theorem c5443MaskScan77 : common5443Scan 77=true := by decide +kernel
theorem c5443MaskScan78 : common5443Scan 78=true := by decide +kernel
theorem c5443MaskScan83 : common5443Scan 83=true := by decide +kernel
end B51ThreeCommon
