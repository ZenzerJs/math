import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_2_0 : d80Check d80S2 [10,20,192,768]=true :=
  d80CheckFast_eq d80S2 [10,20,192,768] ▸ (by decide +kernel : d80CheckFast d80S2 [10,20,192,768]=true)
theorem d80Check_2_1 : d80Check d80S2 [10,20,320,640]=true :=
  d80CheckFast_eq d80S2 [10,20,320,640] ▸ (by decide +kernel : d80CheckFast d80S2 [10,20,320,640]=true)
theorem d80Check_2_2 : d80Check d80S2 [10,68,272,640]=true :=
  d80CheckFast_eq d80S2 [10,68,272,640] ▸ (by decide +kernel : d80CheckFast d80S2 [10,68,272,640]=true)
theorem d80Check_2_3 : d80Check d80S2 [10,68,528,384]=true :=
  d80CheckFast_eq d80S2 [10,68,528,384] ▸ (by decide +kernel : d80CheckFast d80S2 [10,68,528,384]=true)
theorem d80Check_2_4 : d80Check d80S2 [10,132,80,768]=true :=
  d80CheckFast_eq d80S2 [10,132,80,768] ▸ (by decide +kernel : d80CheckFast d80S2 [10,132,80,768]=true)
theorem d80Check_2_5 : d80Check d80S2 [10,132,528,320]=true :=
  d80CheckFast_eq d80S2 [10,132,528,320] ▸ (by decide +kernel : d80CheckFast d80S2 [10,132,528,320]=true)
theorem d80Check_2_6 : d80Check d80S2 [10,260,80,640]=true :=
  d80CheckFast_eq d80S2 [10,260,80,640] ▸ (by decide +kernel : d80CheckFast d80S2 [10,260,80,640]=true)
theorem d80Check_2_7 : d80Check d80S2 [10,260,528,192]=true :=
  d80CheckFast_eq d80S2 [10,260,528,192] ▸ (by decide +kernel : d80CheckFast d80S2 [10,260,528,192]=true)
theorem d80CaseBudget_2_0 :
    d80CaseBudgetFast d80S2 [10,20,192,768]=36 := by decide +kernel
theorem d80CaseBudget_2_1 :
    d80CaseBudgetFast d80S2 [10,20,320,640]=40 := by decide +kernel
theorem d80CaseBudget_2_2 :
    d80CaseBudgetFast d80S2 [10,68,272,640]=55 := by decide +kernel
theorem d80CaseBudget_2_3 :
    d80CaseBudgetFast d80S2 [10,68,528,384]=18 := by decide +kernel
theorem d80CaseBudget_2_4 :
    d80CaseBudgetFast d80S2 [10,132,80,768]=4 := by decide +kernel
theorem d80CaseBudget_2_5 :
    d80CaseBudgetFast d80S2 [10,132,528,320]=3 := by decide +kernel
theorem d80CaseBudget_2_6 :
    d80CaseBudgetFast d80S2 [10,260,80,640]=12 := by decide +kernel
theorem d80CaseBudget_2_7 :
    d80CaseBudgetFast d80S2 [10,260,528,192]=30 := by decide +kernel
end B51ThreeCommon
