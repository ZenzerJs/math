import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan53 : common5443Scan 53=true := by decide +kernel
theorem c5443MaskScan54 : common5443Scan 54=true := by decide +kernel
theorem c5443MaskScan57 : common5443Scan 57=true := by decide +kernel
theorem c5443MaskScan58 : common5443Scan 58=true := by decide +kernel
theorem c5443MaskScan60 : common5443Scan 60=true := by decide +kernel
end B51ThreeCommon
