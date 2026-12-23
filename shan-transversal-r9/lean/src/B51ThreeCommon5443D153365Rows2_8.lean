import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_2_8 : d65Check d65S2 [10,516,80,384]=true :=
  d65CheckFast_eq d65S2 [10,516,80,384] ▸ (by decide +kernel : d65CheckFast d65S2 [10,516,80,384]=true)
theorem d65Check_2_9 : d65Check d65S2 [10,516,272,192]=true :=
  d65CheckFast_eq d65S2 [10,516,272,192] ▸ (by decide +kernel : d65CheckFast d65S2 [10,516,272,192]=true)
theorem d65Check_2_10 : d65Check d65S2 [18,68,136,768]=true :=
  d65CheckFast_eq d65S2 [18,68,136,768] ▸ (by decide +kernel : d65CheckFast d65S2 [18,68,136,768]=true)
theorem d65Check_2_11 : d65Check d65S2 [18,68,264,640]=true :=
  d65CheckFast_eq d65S2 [18,68,264,640] ▸ (by decide +kernel : d65CheckFast d65S2 [18,68,264,640]=true)
theorem d65Check_2_12 : d65Check d65S2 [18,68,520,384]=true :=
  d65CheckFast_eq d65S2 [18,68,520,384] ▸ (by decide +kernel : d65CheckFast d65S2 [18,68,520,384]=true)
theorem d65Check_2_13 : d65Check d65S2 [18,132,72,768]=true :=
  d65CheckFast_eq d65S2 [18,132,72,768] ▸ (by decide +kernel : d65CheckFast d65S2 [18,132,72,768]=true)
theorem d65Check_2_14 : d65Check d65S2 [18,132,520,320]=true :=
  d65CheckFast_eq d65S2 [18,132,520,320] ▸ (by decide +kernel : d65CheckFast d65S2 [18,132,520,320]=true)
theorem d65Check_2_15 : d65Check d65S2 [18,260,72,640]=true :=
  d65CheckFast_eq d65S2 [18,260,72,640] ▸ (by decide +kernel : d65CheckFast d65S2 [18,260,72,640]=true)
end B51ThreeCommon
