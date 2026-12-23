import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_1_8 : d80Check d80S1 [18,260,136,576]=true :=
  d80CheckFast_eq d80S1 [18,260,136,576] ▸ (by decide +kernel : d80CheckFast d80S1 [18,260,136,576]=true)
theorem d80Check_1_9 : d80Check d80S1 [18,260,520,192]=true :=
  d80CheckFast_eq d80S1 [18,260,520,192] ▸ (by decide +kernel : d80CheckFast d80S1 [18,260,520,192]=true)
theorem d80Check_1_10 : d80Check d80S1 [66,132,264,528]=true :=
  d80CheckFast_eq d80S1 [66,132,264,528] ▸ (by decide +kernel : d80CheckFast d80S1 [66,132,264,528]=true)
theorem d80Check_1_11 : d80Check d80S1 [66,260,136,528]=true :=
  d80CheckFast_eq d80S1 [66,260,136,528] ▸ (by decide +kernel : d80CheckFast d80S1 [66,260,136,528]=true)
theorem d80Check_1_12 : d80Check d80S1 [66,260,520,144]=true :=
  d80CheckFast_eq d80S1 [66,260,520,144] ▸ (by decide +kernel : d80CheckFast d80S1 [66,260,520,144]=true)
theorem d80Check_1_13 : d80Check d80S1 [130,260,72,528]=true :=
  d80CheckFast_eq d80S1 [130,260,72,528] ▸ (by decide +kernel : d80CheckFast d80S1 [130,260,72,528]=true)
theorem d80Check_1_14 : d80Check d80S1 [258,516,72,144]=true :=
  d80CheckFast_eq d80S1 [258,516,72,144] ▸ (by decide +kernel : d80CheckFast d80S1 [258,516,72,144]=true)
theorem d80CaseBudget_1_8 :
    d80CaseBudgetFast d80S1 [18,260,136,576]=28 := by decide +kernel
theorem d80CaseBudget_1_9 :
    d80CaseBudgetFast d80S1 [18,260,520,192]=0 := by decide +kernel
theorem d80CaseBudget_1_10 :
    d80CaseBudgetFast d80S1 [66,132,264,528]=24 := by decide +kernel
theorem d80CaseBudget_1_11 :
    d80CaseBudgetFast d80S1 [66,260,136,528]=10 := by decide +kernel
theorem d80CaseBudget_1_12 :
    d80CaseBudgetFast d80S1 [66,260,520,144]=0 := by decide +kernel
theorem d80CaseBudget_1_13 :
    d80CaseBudgetFast d80S1 [130,260,72,528]=7 := by decide +kernel
theorem d80CaseBudget_1_14 :
    d80CaseBudgetFast d80S1 [258,516,72,144]=32 := by decide +kernel
end B51ThreeCommon
