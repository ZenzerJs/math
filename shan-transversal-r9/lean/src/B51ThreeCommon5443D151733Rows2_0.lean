import B51ThreeCommon5443D151733Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d33Check_2_0 : d33Check d33S2 [10,36,192,768]=true :=
  d33CheckFast_eq d33S2 [10,36,192,768] ▸ (by decide +kernel : d33CheckFast d33S2 [10,36,192,768]=true)
theorem d33Check_2_1 : d33Check d33S2 [10,36,320,640]=true :=
  d33CheckFast_eq d33S2 [10,36,320,640] ▸ (by decide +kernel : d33CheckFast d33S2 [10,36,320,640]=true)
theorem d33Check_2_2 : d33Check d33S2 [10,68,160,768]=true :=
  d33CheckFast_eq d33S2 [10,68,160,768] ▸ (by decide +kernel : d33CheckFast d33S2 [10,68,160,768]=true)
theorem d33Check_2_3 : d33Check d33S2 [10,68,544,384]=true :=
  d33CheckFast_eq d33S2 [10,68,544,384] ▸ (by decide +kernel : d33CheckFast d33S2 [10,68,544,384]=true)
theorem d33Check_2_4 : d33Check d33S2 [10,132,544,320]=true :=
  d33CheckFast_eq d33S2 [10,132,544,320] ▸ (by decide +kernel : d33CheckFast d33S2 [10,132,544,320]=true)
theorem d33Check_2_5 : d33Check d33S2 [10,260,544,192]=true :=
  d33CheckFast_eq d33S2 [10,260,544,192] ▸ (by decide +kernel : d33CheckFast d33S2 [10,260,544,192]=true)
theorem d33Check_2_6 : d33Check d33S2 [10,516,160,320]=true :=
  d33CheckFast_eq d33S2 [10,516,160,320] ▸ (by decide +kernel : d33CheckFast d33S2 [10,516,160,320]=true)
theorem d33Check_2_7 : d33Check d33S2 [34,68,136,768]=true :=
  d33CheckFast_eq d33S2 [34,68,136,768] ▸ (by decide +kernel : d33CheckFast d33S2 [34,68,136,768]=true)
end B51ThreeCommon
