import B51ThreeCommon5443D151733Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d33Check_2_8 : d33Check d33S2 [34,68,264,640]=true :=
  d33CheckFast_eq d33S2 [34,68,264,640] ▸ (by decide +kernel : d33CheckFast d33S2 [34,68,264,640]=true)
theorem d33Check_2_9 : d33Check d33S2 [34,68,520,384]=true :=
  d33CheckFast_eq d33S2 [34,68,520,384] ▸ (by decide +kernel : d33CheckFast d33S2 [34,68,520,384]=true)
theorem d33Check_2_10 : d33Check d33S2 [34,132,72,768]=true :=
  d33CheckFast_eq d33S2 [34,132,72,768] ▸ (by decide +kernel : d33CheckFast d33S2 [34,132,72,768]=true)
theorem d33Check_2_11 : d33Check d33S2 [34,132,520,320]=true :=
  d33CheckFast_eq d33S2 [34,132,520,320] ▸ (by decide +kernel : d33CheckFast d33S2 [34,132,520,320]=true)
theorem d33Check_2_12 : d33Check d33S2 [34,260,72,640]=true :=
  d33CheckFast_eq d33S2 [34,260,72,640] ▸ (by decide +kernel : d33CheckFast d33S2 [34,260,72,640]=true)
theorem d33Check_2_13 : d33Check d33S2 [34,260,520,192]=true :=
  d33CheckFast_eq d33S2 [34,260,520,192] ▸ (by decide +kernel : d33CheckFast d33S2 [34,260,520,192]=true)
theorem d33Check_2_14 : d33Check d33S2 [34,516,72,384]=true :=
  d33CheckFast_eq d33S2 [34,516,72,384] ▸ (by decide +kernel : d33CheckFast d33S2 [34,516,72,384]=true)
theorem d33Check_2_15 : d33Check d33S2 [34,516,136,320]=true :=
  d33CheckFast_eq d33S2 [34,516,136,320] ▸ (by decide +kernel : d33CheckFast d33S2 [34,516,136,320]=true)
end B51ThreeCommon
