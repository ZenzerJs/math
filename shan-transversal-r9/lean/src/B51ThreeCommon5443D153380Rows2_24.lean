import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_2_24 : d80Check d80S2 [130,260,72,528]=true :=
  d80CheckFast_eq d80S2 [130,260,72,528] ▸ (by decide +kernel : d80CheckFast d80S2 [130,260,72,528]=true)
theorem d80Check_2_25 : d80Check d80S2 [130,260,520,80]=true :=
  d80CheckFast_eq d80S2 [130,260,520,80] ▸ (by decide +kernel : d80CheckFast d80S2 [130,260,520,80]=true)
theorem d80Check_2_26 : d80Check d80S2 [130,516,72,272]=true :=
  d80CheckFast_eq d80S2 [130,516,72,272] ▸ (by decide +kernel : d80CheckFast d80S2 [130,516,72,272]=true)
theorem d80Check_2_27 : d80Check d80S2 [130,516,264,80]=true :=
  d80CheckFast_eq d80S2 [130,516,264,80] ▸ (by decide +kernel : d80CheckFast d80S2 [130,516,264,80]=true)
theorem d80Check_2_28 : d80Check d80S2 [258,516,136,80]=true :=
  d80CheckFast_eq d80S2 [258,516,136,80] ▸ (by decide +kernel : d80CheckFast d80S2 [258,516,136,80]=true)
theorem d80CaseBudget_2_24 :
    d80CaseBudgetFast d80S2 [130,260,72,528]=6 := by decide +kernel
theorem d80CaseBudget_2_25 :
    d80CaseBudgetFast d80S2 [130,260,520,80]=0 := by decide +kernel
theorem d80CaseBudget_2_26 :
    d80CaseBudgetFast d80S2 [130,516,72,272]=8 := by decide +kernel
theorem d80CaseBudget_2_27 :
    d80CaseBudgetFast d80S2 [130,516,264,80]=12 := by decide +kernel
theorem d80CaseBudget_2_28 :
    d80CaseBudgetFast d80S2 [258,516,136,80]=6 := by decide +kernel
end B51ThreeCommon
