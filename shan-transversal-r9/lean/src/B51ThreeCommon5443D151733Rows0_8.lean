import B51ThreeCommon5443D151733Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d33Check_0_8 : d33Check d33S0 [66,132,264,544]=true :=
  d33CheckFast_eq d33S0 [66,132,264,544] ▸ (by decide +kernel : d33CheckFast d33S0 [66,132,264,544]=true)
theorem d33Check_0_9 : d33Check d33S0 [66,260,40,640]=true :=
  d33CheckFast_eq d33S0 [66,260,40,640] ▸ (by decide +kernel : d33CheckFast d33S0 [66,260,40,640]=true)
theorem d33Check_0_10 : d33Check d33S0 [66,260,136,544]=true :=
  d33CheckFast_eq d33S0 [66,260,136,544] ▸ (by decide +kernel : d33CheckFast d33S0 [66,260,136,544]=true)
theorem d33Check_0_11 : d33Check d33S0 [66,260,520,160]=true :=
  d33CheckFast_eq d33S0 [66,260,520,160] ▸ (by decide +kernel : d33CheckFast d33S0 [66,260,520,160]=true)
theorem d33Check_0_12 : d33Check d33S0 [130,260,40,576]=true :=
  d33CheckFast_eq d33S0 [130,260,40,576] ▸ (by decide +kernel : d33CheckFast d33S0 [130,260,40,576]=true)
theorem d33Check_0_13 : d33Check d33S0 [130,260,72,544]=true :=
  d33CheckFast_eq d33S0 [130,260,72,544] ▸ (by decide +kernel : d33CheckFast d33S0 [130,260,72,544]=true)
theorem d33Check_0_14 : d33Check d33S0 [258,516,72,160]=true :=
  d33CheckFast_eq d33S0 [258,516,72,160] ▸ (by decide +kernel : d33CheckFast d33S0 [258,516,72,160]=true)
end B51ThreeCommon
