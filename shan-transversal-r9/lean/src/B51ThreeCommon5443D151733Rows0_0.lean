import B51ThreeCommon5443D151733Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d33Check_0_0 : d33Check d33S0 [10,36,320,640]=true :=
  d33CheckFast_eq d33S0 [10,36,320,640] ▸ (by decide +kernel : d33CheckFast d33S0 [10,36,320,640]=true)
theorem d33Check_0_1 : d33Check d33S0 [10,68,288,640]=true :=
  d33CheckFast_eq d33S0 [10,68,288,640] ▸ (by decide +kernel : d33CheckFast d33S0 [10,68,288,640]=true)
theorem d33Check_0_2 : d33Check d33S0 [10,132,288,576]=true :=
  d33CheckFast_eq d33S0 [10,132,288,576] ▸ (by decide +kernel : d33CheckFast d33S0 [10,132,288,576]=true)
theorem d33Check_0_3 : d33Check d33S0 [10,260,160,576]=true :=
  d33CheckFast_eq d33S0 [10,260,160,576] ▸ (by decide +kernel : d33CheckFast d33S0 [10,260,160,576]=true)
theorem d33Check_0_4 : d33Check d33S0 [34,68,264,640]=true :=
  d33CheckFast_eq d33S0 [34,68,264,640] ▸ (by decide +kernel : d33CheckFast d33S0 [34,68,264,640]=true)
theorem d33Check_0_5 : d33Check d33S0 [34,132,264,576]=true :=
  d33CheckFast_eq d33S0 [34,132,264,576] ▸ (by decide +kernel : d33CheckFast d33S0 [34,132,264,576]=true)
theorem d33Check_0_6 : d33Check d33S0 [34,260,72,640]=true :=
  d33CheckFast_eq d33S0 [34,260,72,640] ▸ (by decide +kernel : d33CheckFast d33S0 [34,260,72,640]=true)
theorem d33Check_0_7 : d33Check d33S0 [34,260,136,576]=true :=
  d33CheckFast_eq d33S0 [34,260,136,576] ▸ (by decide +kernel : d33CheckFast d33S0 [34,260,136,576]=true)
end B51ThreeCommon
