import B51ThreeCommon5443D151733Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d33Check_2_24 : d33Check d33S2 [130,260,72,544]=true :=
  d33CheckFast_eq d33S2 [130,260,72,544] ▸ (by decide +kernel : d33CheckFast d33S2 [130,260,72,544]=true)
theorem d33Check_2_25 : d33Check d33S2 [130,516,40,320]=true :=
  d33CheckFast_eq d33S2 [130,516,40,320] ▸ (by decide +kernel : d33CheckFast d33S2 [130,516,40,320]=true)
theorem d33Check_2_26 : d33Check d33S2 [258,516,40,192]=true :=
  d33CheckFast_eq d33S2 [258,516,40,192] ▸ (by decide +kernel : d33CheckFast d33S2 [258,516,40,192]=true)
theorem d33Check_2_27 : d33Check d33S2 [258,516,72,160]=true :=
  d33CheckFast_eq d33S2 [258,516,72,160] ▸ (by decide +kernel : d33CheckFast d33S2 [258,516,72,160]=true)
end B51ThreeCommon
