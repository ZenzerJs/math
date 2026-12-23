import B51ThreeCommon5443OrbitCore
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem c5443MaskScan39 : common5443Scan 39=true := by decide +kernel
theorem c5443MaskScan43 : common5443Scan 43=true := by decide +kernel
theorem c5443MaskScan45 : common5443Scan 45=true := by decide +kernel
theorem c5443MaskScan46 : common5443Scan 46=true := by decide +kernel
theorem c5443MaskScan51 : common5443Scan 51=true := by decide +kernel
end B51ThreeCommon
