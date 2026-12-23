import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_0_0 : d80Check d80S0 [10,20,320,640]=true :=
  d80CheckFast_eq d80S0 [10,20,320,640] ▸ (by decide +kernel : d80CheckFast d80S0 [10,20,320,640]=true)
theorem d80Check_0_1 : d80Check d80S0 [10,68,272,640]=true :=
  d80CheckFast_eq d80S0 [10,68,272,640] ▸ (by decide +kernel : d80CheckFast d80S0 [10,68,272,640]=true)
theorem d80Check_0_2 : d80Check d80S0 [10,132,272,576]=true :=
  d80CheckFast_eq d80S0 [10,132,272,576] ▸ (by decide +kernel : d80CheckFast d80S0 [10,132,272,576]=true)
theorem d80Check_0_3 : d80Check d80S0 [10,260,80,640]=true :=
  d80CheckFast_eq d80S0 [10,260,80,640] ▸ (by decide +kernel : d80CheckFast d80S0 [10,260,80,640]=true)
theorem d80Check_0_4 : d80Check d80S0 [10,260,144,576]=true :=
  d80CheckFast_eq d80S0 [10,260,144,576] ▸ (by decide +kernel : d80CheckFast d80S0 [10,260,144,576]=true)
theorem d80Check_0_5 : d80Check d80S0 [18,68,264,640]=true :=
  d80CheckFast_eq d80S0 [18,68,264,640] ▸ (by decide +kernel : d80CheckFast d80S0 [18,68,264,640]=true)
theorem d80Check_0_6 : d80Check d80S0 [18,132,264,576]=true :=
  d80CheckFast_eq d80S0 [18,132,264,576] ▸ (by decide +kernel : d80CheckFast d80S0 [18,132,264,576]=true)
theorem d80Check_0_7 : d80Check d80S0 [18,260,72,640]=true :=
  d80CheckFast_eq d80S0 [18,260,72,640] ▸ (by decide +kernel : d80CheckFast d80S0 [18,260,72,640]=true)
theorem d80CaseBudget_0_0 :
    d80CaseBudgetFast d80S0 [10,20,320,640]=140 := by decide +kernel
theorem d80CaseBudget_0_1 :
    d80CaseBudgetFast d80S0 [10,68,272,640]=21 := by decide +kernel
theorem d80CaseBudget_0_2 :
    d80CaseBudgetFast d80S0 [10,132,272,576]=24 := by decide +kernel
theorem d80CaseBudget_0_3 :
    d80CaseBudgetFast d80S0 [10,260,80,640]=12 := by decide +kernel
theorem d80CaseBudget_0_4 :
    d80CaseBudgetFast d80S0 [10,260,144,576]=12 := by decide +kernel
theorem d80CaseBudget_0_5 :
    d80CaseBudgetFast d80S0 [18,68,264,640]=60 := by decide +kernel
theorem d80CaseBudget_0_6 :
    d80CaseBudgetFast d80S0 [18,132,264,576]=120 := by decide +kernel
theorem d80CaseBudget_0_7 :
    d80CaseBudgetFast d80S0 [18,260,72,640]=80 := by decide +kernel
end B51ThreeCommon
