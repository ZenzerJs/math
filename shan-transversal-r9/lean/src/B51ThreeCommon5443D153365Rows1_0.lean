import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_1_0 : d65Check d65S1 [10,20,320,640]=true :=
  d65CheckFast_eq d65S1 [10,20,320,640] ▸ (by decide +kernel : d65CheckFast d65S1 [10,20,320,640]=true)
theorem d65Check_1_1 : d65Check d65S1 [10,68,272,640]=true :=
  d65CheckFast_eq d65S1 [10,68,272,640] ▸ (by decide +kernel : d65CheckFast d65S1 [10,68,272,640]=true)
theorem d65Check_1_2 : d65Check d65S1 [10,132,272,576]=true :=
  d65CheckFast_eq d65S1 [10,132,272,576] ▸ (by decide +kernel : d65CheckFast d65S1 [10,132,272,576]=true)
theorem d65Check_1_3 : d65Check d65S1 [10,260,144,576]=true :=
  d65CheckFast_eq d65S1 [10,260,144,576] ▸ (by decide +kernel : d65CheckFast d65S1 [10,260,144,576]=true)
theorem d65Check_1_4 : d65Check d65S1 [10,260,528,192]=true :=
  d65CheckFast_eq d65S1 [10,260,528,192] ▸ (by decide +kernel : d65CheckFast d65S1 [10,260,528,192]=true)
theorem d65Check_1_5 : d65Check d65S1 [18,68,264,640]=true :=
  d65CheckFast_eq d65S1 [18,68,264,640] ▸ (by decide +kernel : d65CheckFast d65S1 [18,68,264,640]=true)
theorem d65Check_1_6 : d65Check d65S1 [18,132,264,576]=true :=
  d65CheckFast_eq d65S1 [18,132,264,576] ▸ (by decide +kernel : d65CheckFast d65S1 [18,132,264,576]=true)
theorem d65Check_1_7 : d65Check d65S1 [18,260,72,640]=true :=
  d65CheckFast_eq d65S1 [18,260,72,640] ▸ (by decide +kernel : d65CheckFast d65S1 [18,260,72,640]=true)
end B51ThreeCommon
