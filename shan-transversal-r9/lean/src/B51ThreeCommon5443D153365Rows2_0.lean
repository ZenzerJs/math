import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_2_0 : d65Check d65S2 [10,20,192,768]=true :=
  d65CheckFast_eq d65S2 [10,20,192,768] ▸ (by decide +kernel : d65CheckFast d65S2 [10,20,192,768]=true)
theorem d65Check_2_1 : d65Check d65S2 [10,20,320,640]=true :=
  d65CheckFast_eq d65S2 [10,20,320,640] ▸ (by decide +kernel : d65CheckFast d65S2 [10,20,320,640]=true)
theorem d65Check_2_2 : d65Check d65S2 [10,68,272,640]=true :=
  d65CheckFast_eq d65S2 [10,68,272,640] ▸ (by decide +kernel : d65CheckFast d65S2 [10,68,272,640]=true)
theorem d65Check_2_3 : d65Check d65S2 [10,68,528,384]=true :=
  d65CheckFast_eq d65S2 [10,68,528,384] ▸ (by decide +kernel : d65CheckFast d65S2 [10,68,528,384]=true)
theorem d65Check_2_4 : d65Check d65S2 [10,132,80,768]=true :=
  d65CheckFast_eq d65S2 [10,132,80,768] ▸ (by decide +kernel : d65CheckFast d65S2 [10,132,80,768]=true)
theorem d65Check_2_5 : d65Check d65S2 [10,132,528,320]=true :=
  d65CheckFast_eq d65S2 [10,132,528,320] ▸ (by decide +kernel : d65CheckFast d65S2 [10,132,528,320]=true)
theorem d65Check_2_6 : d65Check d65S2 [10,260,80,640]=true :=
  d65CheckFast_eq d65S2 [10,260,80,640] ▸ (by decide +kernel : d65CheckFast d65S2 [10,260,80,640]=true)
theorem d65Check_2_7 : d65Check d65S2 [10,260,528,192]=true :=
  d65CheckFast_eq d65S2 [10,260,528,192] ▸ (by decide +kernel : d65CheckFast d65S2 [10,260,528,192]=true)
end B51ThreeCommon
