import B51ThreeCommon5443D151733Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d33Check_2_16 : d33Check d33S2 [34,516,264,192]=true :=
  d33CheckFast_eq d33S2 [34,516,264,192] ▸ (by decide +kernel : d33CheckFast d33S2 [34,516,264,192]=true)
theorem d33Check_2_17 : d33Check d33S2 [66,132,40,768]=true :=
  d33CheckFast_eq d33S2 [66,132,40,768] ▸ (by decide +kernel : d33CheckFast d33S2 [66,132,40,768]=true)
theorem d33Check_2_18 : d33Check d33S2 [66,132,264,544]=true :=
  d33CheckFast_eq d33S2 [66,132,264,544] ▸ (by decide +kernel : d33CheckFast d33S2 [66,132,264,544]=true)
theorem d33Check_2_19 : d33Check d33S2 [66,260,40,640]=true :=
  d33CheckFast_eq d33S2 [66,260,40,640] ▸ (by decide +kernel : d33CheckFast d33S2 [66,260,40,640]=true)
theorem d33Check_2_20 : d33Check d33S2 [66,260,136,544]=true :=
  d33CheckFast_eq d33S2 [66,260,136,544] ▸ (by decide +kernel : d33CheckFast d33S2 [66,260,136,544]=true)
theorem d33Check_2_21 : d33Check d33S2 [66,260,520,160]=true :=
  d33CheckFast_eq d33S2 [66,260,520,160] ▸ (by decide +kernel : d33CheckFast d33S2 [66,260,520,160]=true)
theorem d33Check_2_22 : d33Check d33S2 [66,516,40,384]=true :=
  d33CheckFast_eq d33S2 [66,516,40,384] ▸ (by decide +kernel : d33CheckFast d33S2 [66,516,40,384]=true)
theorem d33Check_2_23 : d33Check d33S2 [66,516,264,160]=true :=
  d33CheckFast_eq d33S2 [66,516,264,160] ▸ (by decide +kernel : d33CheckFast d33S2 [66,516,264,160]=true)
end B51ThreeCommon
