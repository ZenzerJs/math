import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_2_24 : d65Check d65S2 [130,260,72,528]=true :=
  d65CheckFast_eq d65S2 [130,260,72,528] ▸ (by decide +kernel : d65CheckFast d65S2 [130,260,72,528]=true)
theorem d65Check_2_25 : d65Check d65S2 [130,260,520,80]=true :=
  d65CheckFast_eq d65S2 [130,260,520,80] ▸ (by decide +kernel : d65CheckFast d65S2 [130,260,520,80]=true)
theorem d65Check_2_26 : d65Check d65S2 [130,516,72,272]=true :=
  d65CheckFast_eq d65S2 [130,516,72,272] ▸ (by decide +kernel : d65CheckFast d65S2 [130,516,72,272]=true)
theorem d65Check_2_27 : d65Check d65S2 [130,516,264,80]=true :=
  d65CheckFast_eq d65S2 [130,516,264,80] ▸ (by decide +kernel : d65CheckFast d65S2 [130,516,264,80]=true)
theorem d65Check_2_28 : d65Check d65S2 [258,516,136,80]=true :=
  d65CheckFast_eq d65S2 [258,516,136,80] ▸ (by decide +kernel : d65CheckFast d65S2 [258,516,136,80]=true)
end B51ThreeCommon
