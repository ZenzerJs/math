import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_1_0 : d80Check d80S1 [10,20,320,640]=true :=
  d80CheckFast_eq d80S1 [10,20,320,640] ▸ (by decide +kernel : d80CheckFast d80S1 [10,20,320,640]=true)
theorem d80Check_1_1 : d80Check d80S1 [10,68,272,640]=true :=
  d80CheckFast_eq d80S1 [10,68,272,640] ▸ (by decide +kernel : d80CheckFast d80S1 [10,68,272,640]=true)
theorem d80Check_1_2 : d80Check d80S1 [10,132,272,576]=true :=
  d80CheckFast_eq d80S1 [10,132,272,576] ▸ (by decide +kernel : d80CheckFast d80S1 [10,132,272,576]=true)
theorem d80Check_1_3 : d80Check d80S1 [10,260,144,576]=true :=
  d80CheckFast_eq d80S1 [10,260,144,576] ▸ (by decide +kernel : d80CheckFast d80S1 [10,260,144,576]=true)
theorem d80Check_1_4 : d80Check d80S1 [10,260,528,192]=true :=
  d80CheckFast_eq d80S1 [10,260,528,192] ▸ (by decide +kernel : d80CheckFast d80S1 [10,260,528,192]=true)
theorem d80Check_1_5 : d80Check d80S1 [18,68,264,640]=true :=
  d80CheckFast_eq d80S1 [18,68,264,640] ▸ (by decide +kernel : d80CheckFast d80S1 [18,68,264,640]=true)
theorem d80Check_1_6 : d80Check d80S1 [18,132,264,576]=true :=
  d80CheckFast_eq d80S1 [18,132,264,576] ▸ (by decide +kernel : d80CheckFast d80S1 [18,132,264,576]=true)
theorem d80Check_1_7 : d80Check d80S1 [18,260,72,640]=true :=
  d80CheckFast_eq d80S1 [18,260,72,640] ▸ (by decide +kernel : d80CheckFast d80S1 [18,260,72,640]=true)
theorem d80CaseBudget_1_0 :
    d80CaseBudgetFast d80S1 [10,20,320,640]=18 := by decide +kernel
theorem d80CaseBudget_1_1 :
    d80CaseBudgetFast d80S1 [10,68,272,640]=0 := by decide +kernel
theorem d80CaseBudget_1_2 :
    d80CaseBudgetFast d80S1 [10,132,272,576]=25 := by decide +kernel
theorem d80CaseBudget_1_3 :
    d80CaseBudgetFast d80S1 [10,260,144,576]=16 := by decide +kernel
theorem d80CaseBudget_1_4 :
    d80CaseBudgetFast d80S1 [10,260,528,192]=9 := by decide +kernel
theorem d80CaseBudget_1_5 :
    d80CaseBudgetFast d80S1 [18,68,264,640]=8 := by decide +kernel
theorem d80CaseBudget_1_6 :
    d80CaseBudgetFast d80S1 [18,132,264,576]=18 := by decide +kernel
theorem d80CaseBudget_1_7 :
    d80CaseBudgetFast d80S1 [18,260,72,640]=12 := by decide +kernel
end B51ThreeCommon
