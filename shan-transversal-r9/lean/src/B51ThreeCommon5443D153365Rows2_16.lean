import B51ThreeCommon5443D153365Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d65Check_2_16 : d65Check d65S2 [18,260,520,192]=true :=
  d65CheckFast_eq d65S2 [18,260,520,192] ▸ (by decide +kernel : d65CheckFast d65S2 [18,260,520,192]=true)
theorem d65Check_2_17 : d65Check d65S2 [18,516,72,384]=true :=
  d65CheckFast_eq d65S2 [18,516,72,384] ▸ (by decide +kernel : d65CheckFast d65S2 [18,516,72,384]=true)
theorem d65Check_2_18 : d65Check d65S2 [18,516,136,320]=true :=
  d65CheckFast_eq d65S2 [18,516,136,320] ▸ (by decide +kernel : d65CheckFast d65S2 [18,516,136,320]=true)
theorem d65Check_2_19 : d65Check d65S2 [18,516,264,192]=true :=
  d65CheckFast_eq d65S2 [18,516,264,192] ▸ (by decide +kernel : d65CheckFast d65S2 [18,516,264,192]=true)
theorem d65Check_2_20 : d65Check d65S2 [66,132,264,528]=true :=
  d65CheckFast_eq d65S2 [66,132,264,528] ▸ (by decide +kernel : d65CheckFast d65S2 [66,132,264,528]=true)
theorem d65Check_2_21 : d65Check d65S2 [66,132,520,272]=true :=
  d65CheckFast_eq d65S2 [66,132,520,272] ▸ (by decide +kernel : d65CheckFast d65S2 [66,132,520,272]=true)
theorem d65Check_2_22 : d65Check d65S2 [66,260,136,528]=true :=
  d65CheckFast_eq d65S2 [66,260,136,528] ▸ (by decide +kernel : d65CheckFast d65S2 [66,260,136,528]=true)
theorem d65Check_2_23 : d65Check d65S2 [66,516,136,272]=true :=
  d65CheckFast_eq d65S2 [66,516,136,272] ▸ (by decide +kernel : d65CheckFast d65S2 [66,516,136,272]=true)
end B51ThreeCommon
