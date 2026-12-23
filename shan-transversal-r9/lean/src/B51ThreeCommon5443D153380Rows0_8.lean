import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_0_8 : d80Check d80S0 [18,260,136,576]=true :=
  d80CheckFast_eq d80S0 [18,260,136,576] ▸ (by decide +kernel : d80CheckFast d80S0 [18,260,136,576]=true)
theorem d80Check_0_9 : d80Check d80S0 [66,132,264,528]=true :=
  d80CheckFast_eq d80S0 [66,132,264,528] ▸ (by decide +kernel : d80CheckFast d80S0 [66,132,264,528]=true)
theorem d80Check_0_10 : d80Check d80S0 [66,260,136,528]=true :=
  d80CheckFast_eq d80S0 [66,260,136,528] ▸ (by decide +kernel : d80CheckFast d80S0 [66,260,136,528]=true)
theorem d80Check_0_11 : d80Check d80S0 [66,260,520,144]=true :=
  d80CheckFast_eq d80S0 [66,260,520,144] ▸ (by decide +kernel : d80CheckFast d80S0 [66,260,520,144]=true)
theorem d80Check_0_12 : d80Check d80S0 [130,260,72,528]=true :=
  d80CheckFast_eq d80S0 [130,260,72,528] ▸ (by decide +kernel : d80CheckFast d80S0 [130,260,72,528]=true)
theorem d80Check_0_13 : d80Check d80S0 [130,260,520,80]=true :=
  d80CheckFast_eq d80S0 [130,260,520,80] ▸ (by decide +kernel : d80CheckFast d80S0 [130,260,520,80]=true)
theorem d80Check_0_14 : d80Check d80S0 [258,516,72,144]=true :=
  d80CheckFast_eq d80S0 [258,516,72,144] ▸ (by decide +kernel : d80CheckFast d80S0 [258,516,72,144]=true)
theorem d80Check_0_15 : d80Check d80S0 [258,516,136,80]=true :=
  d80CheckFast_eq d80S0 [258,516,136,80] ▸ (by decide +kernel : d80CheckFast d80S0 [258,516,136,80]=true)
theorem d80CaseBudget_0_8 :
    d80CaseBudgetFast d80S0 [18,260,136,576]=112 := by decide +kernel
theorem d80CaseBudget_0_9 :
    d80CaseBudgetFast d80S0 [66,132,264,528]=0 := by decide +kernel
theorem d80CaseBudget_0_10 :
    d80CaseBudgetFast d80S0 [66,260,136,528]=0 := by decide +kernel
theorem d80CaseBudget_0_11 :
    d80CaseBudgetFast d80S0 [66,260,520,144]=0 := by decide +kernel
theorem d80CaseBudget_0_12 :
    d80CaseBudgetFast d80S0 [130,260,72,528]=0 := by decide +kernel
theorem d80CaseBudget_0_13 :
    d80CaseBudgetFast d80S0 [130,260,520,80]=0 := by decide +kernel
theorem d80CaseBudget_0_14 :
    d80CaseBudgetFast d80S0 [258,516,72,144]=0 := by decide +kernel
theorem d80CaseBudget_0_15 :
    d80CaseBudgetFast d80S0 [258,516,136,80]=0 := by decide +kernel
end B51ThreeCommon
