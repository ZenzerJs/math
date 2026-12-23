import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_1_8 :
    d46CaseBudgetFast d46S1 [10,516,288,192]=65 := by decide +kernel
theorem d46Check_1_8 : d46Check d46S1 [10,516,288,192]=true :=
  d46CheckFast_eq d46S1 [10,516,288,192] ▸ (by decide +kernel : d46CheckFast d46S1 [10,516,288,192]=true)
theorem d46CaseBudget_1_9 :
    d46CaseBudgetFast d46S1 [34,68,136,768]=132 := by decide +kernel
theorem d46Check_1_9 : d46Check d46S1 [34,68,136,768]=true :=
  d46CheckFast_eq d46S1 [34,68,136,768] ▸ (by decide +kernel : d46CheckFast d46S1 [34,68,136,768]=true)
theorem d46CaseBudget_1_10 :
    d46CaseBudgetFast d46S1 [34,68,264,640]=48 := by decide +kernel
theorem d46Check_1_10 : d46Check d46S1 [34,68,264,640]=true :=
  d46CheckFast_eq d46S1 [34,68,264,640] ▸ (by decide +kernel : d46CheckFast d46S1 [34,68,264,640]=true)
theorem d46CaseBudget_1_11 :
    d46CaseBudgetFast d46S1 [34,68,520,384]=32 := by decide +kernel
theorem d46Check_1_11 : d46Check d46S1 [34,68,520,384]=true :=
  d46CheckFast_eq d46S1 [34,68,520,384] ▸ (by decide +kernel : d46CheckFast d46S1 [34,68,520,384]=true)
theorem d46CaseBudget_1_12 :
    d46CaseBudgetFast d46S1 [34,132,72,768]=26 := by decide +kernel
theorem d46Check_1_12 : d46Check d46S1 [34,132,72,768]=true :=
  d46CheckFast_eq d46S1 [34,132,72,768] ▸ (by decide +kernel : d46CheckFast d46S1 [34,132,72,768]=true)
theorem d46CaseBudget_1_13 :
    d46CaseBudgetFast d46S1 [34,132,520,320]=22 := by decide +kernel
theorem d46Check_1_13 : d46Check d46S1 [34,132,520,320]=true :=
  d46CheckFast_eq d46S1 [34,132,520,320] ▸ (by decide +kernel : d46CheckFast d46S1 [34,132,520,320]=true)
theorem d46CaseBudget_1_14 :
    d46CaseBudgetFast d46S1 [34,260,72,640]=91 := by decide +kernel
theorem d46Check_1_14 : d46Check d46S1 [34,260,72,640]=true :=
  d46CheckFast_eq d46S1 [34,260,72,640] ▸ (by decide +kernel : d46CheckFast d46S1 [34,260,72,640]=true)
theorem d46CaseBudget_1_15 :
    d46CaseBudgetFast d46S1 [34,260,520,192]=247 := by decide +kernel
theorem d46Check_1_15 : d46Check d46S1 [34,260,520,192]=true :=
  d46CheckFast_eq d46S1 [34,260,520,192] ▸ (by decide +kernel : d46CheckFast d46S1 [34,260,520,192]=true)
end B51ThreeCommon
