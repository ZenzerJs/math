import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_0_8 : d65Check d65S0 [18,260,136,576]=true :=
  d65CheckFast_eq d65S0 [18,260,136,576] ▸ (by decide +kernel : d65CheckFast d65S0 [18,260,136,576]=true)
theorem d65Check_0_9 : d65Check d65S0 [66,132,264,528]=true :=
  d65CheckFast_eq d65S0 [66,132,264,528] ▸ (by decide +kernel : d65CheckFast d65S0 [66,132,264,528]=true)
theorem d65Check_0_10 : d65Check d65S0 [66,260,136,528]=true :=
  d65CheckFast_eq d65S0 [66,260,136,528] ▸ (by decide +kernel : d65CheckFast d65S0 [66,260,136,528]=true)
theorem d65Check_0_11 : d65Check d65S0 [66,260,520,144]=true :=
  d65CheckFast_eq d65S0 [66,260,520,144] ▸ (by decide +kernel : d65CheckFast d65S0 [66,260,520,144]=true)
theorem d65Check_0_12 : d65Check d65S0 [130,260,72,528]=true :=
  d65CheckFast_eq d65S0 [130,260,72,528] ▸ (by decide +kernel : d65CheckFast d65S0 [130,260,72,528]=true)
theorem d65Check_0_13 : d65Check d65S0 [130,260,520,80]=true :=
  d65CheckFast_eq d65S0 [130,260,520,80] ▸ (by decide +kernel : d65CheckFast d65S0 [130,260,520,80]=true)
theorem d65Check_0_14 : d65Check d65S0 [258,516,72,144]=true :=
  d65CheckFast_eq d65S0 [258,516,72,144] ▸ (by decide +kernel : d65CheckFast d65S0 [258,516,72,144]=true)
theorem d65Check_0_15 : d65Check d65S0 [258,516,136,80]=true :=
  d65CheckFast_eq d65S0 [258,516,136,80] ▸ (by decide +kernel : d65CheckFast d65S0 [258,516,136,80]=true)
end B51ThreeCommon
