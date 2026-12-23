import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan85 : common5443Scan 85=true := by decide +kernel
theorem c5443MaskScan86 : common5443Scan 86=true := by decide +kernel
theorem c5443MaskScan89 : common5443Scan 89=true := by decide +kernel
theorem c5443MaskScan90 : common5443Scan 90=true := by decide +kernel
theorem c5443MaskScan92 : common5443Scan 92=true := by decide +kernel
end B51ThreeCommon
