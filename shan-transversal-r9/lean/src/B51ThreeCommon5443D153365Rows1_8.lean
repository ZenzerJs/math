import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_1_8 : d65Check d65S1 [18,260,136,576]=true :=
  d65CheckFast_eq d65S1 [18,260,136,576] ▸ (by decide +kernel : d65CheckFast d65S1 [18,260,136,576]=true)
theorem d65Check_1_9 : d65Check d65S1 [18,260,520,192]=true :=
  d65CheckFast_eq d65S1 [18,260,520,192] ▸ (by decide +kernel : d65CheckFast d65S1 [18,260,520,192]=true)
theorem d65Check_1_10 : d65Check d65S1 [66,132,264,528]=true :=
  d65CheckFast_eq d65S1 [66,132,264,528] ▸ (by decide +kernel : d65CheckFast d65S1 [66,132,264,528]=true)
theorem d65Check_1_11 : d65Check d65S1 [66,260,136,528]=true :=
  d65CheckFast_eq d65S1 [66,260,136,528] ▸ (by decide +kernel : d65CheckFast d65S1 [66,260,136,528]=true)
theorem d65Check_1_12 : d65Check d65S1 [66,260,520,144]=true :=
  d65CheckFast_eq d65S1 [66,260,520,144] ▸ (by decide +kernel : d65CheckFast d65S1 [66,260,520,144]=true)
theorem d65Check_1_13 : d65Check d65S1 [130,260,72,528]=true :=
  d65CheckFast_eq d65S1 [130,260,72,528] ▸ (by decide +kernel : d65CheckFast d65S1 [130,260,72,528]=true)
theorem d65Check_1_14 : d65Check d65S1 [258,516,72,144]=true :=
  d65CheckFast_eq d65S1 [258,516,72,144] ▸ (by decide +kernel : d65CheckFast d65S1 [258,516,72,144]=true)
end B51ThreeCommon
