import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_2_8 : d80Check d80S2 [10,516,80,384]=true :=
  d80CheckFast_eq d80S2 [10,516,80,384] ▸ (by decide +kernel : d80CheckFast d80S2 [10,516,80,384]=true)
theorem d80Check_2_9 : d80Check d80S2 [10,516,272,192]=true :=
  d80CheckFast_eq d80S2 [10,516,272,192] ▸ (by decide +kernel : d80CheckFast d80S2 [10,516,272,192]=true)
theorem d80Check_2_10 : d80Check d80S2 [18,68,136,768]=true :=
  d80CheckFast_eq d80S2 [18,68,136,768] ▸ (by decide +kernel : d80CheckFast d80S2 [18,68,136,768]=true)
theorem d80Check_2_11 : d80Check d80S2 [18,68,264,640]=true :=
  d80CheckFast_eq d80S2 [18,68,264,640] ▸ (by decide +kernel : d80CheckFast d80S2 [18,68,264,640]=true)
theorem d80Check_2_12 : d80Check d80S2 [18,68,520,384]=true :=
  d80CheckFast_eq d80S2 [18,68,520,384] ▸ (by decide +kernel : d80CheckFast d80S2 [18,68,520,384]=true)
theorem d80Check_2_13 : d80Check d80S2 [18,132,72,768]=true :=
  d80CheckFast_eq d80S2 [18,132,72,768] ▸ (by decide +kernel : d80CheckFast d80S2 [18,132,72,768]=true)
theorem d80Check_2_14 : d80Check d80S2 [18,132,520,320]=true :=
  d80CheckFast_eq d80S2 [18,132,520,320] ▸ (by decide +kernel : d80CheckFast d80S2 [18,132,520,320]=true)
theorem d80Check_2_15 : d80Check d80S2 [18,260,72,640]=true :=
  d80CheckFast_eq d80S2 [18,260,72,640] ▸ (by decide +kernel : d80CheckFast d80S2 [18,260,72,640]=true)
theorem d80CaseBudget_2_8 :
    d80CaseBudgetFast d80S2 [10,516,80,384]=4 := by decide +kernel
theorem d80CaseBudget_2_9 :
    d80CaseBudgetFast d80S2 [10,516,272,192]=16 := by decide +kernel
theorem d80CaseBudget_2_10 :
    d80CaseBudgetFast d80S2 [18,68,136,768]=30 := by decide +kernel
theorem d80CaseBudget_2_11 :
    d80CaseBudgetFast d80S2 [18,68,264,640]=100 := by decide +kernel
theorem d80CaseBudget_2_12 :
    d80CaseBudgetFast d80S2 [18,68,520,384]=12 := by decide +kernel
theorem d80CaseBudget_2_13 :
    d80CaseBudgetFast d80S2 [18,132,72,768]=8 := by decide +kernel
theorem d80CaseBudget_2_14 :
    d80CaseBudgetFast d80S2 [18,132,520,320]=45 := by decide +kernel
theorem d80CaseBudget_2_15 :
    d80CaseBudgetFast d80S2 [18,260,72,640]=6 := by decide +kernel
end B51ThreeCommon
