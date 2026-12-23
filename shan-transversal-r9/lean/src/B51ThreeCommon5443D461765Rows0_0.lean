import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_0_0 :
    d46CaseBudgetFast d46S0 [10,36,320,640]=99 := by decide +kernel
theorem d46Check_0_0 : d46Check d46S0 [10,36,320,640]=true :=
  d46CheckFast_eq d46S0 [10,36,320,640] ▸ (by decide +kernel : d46CheckFast d46S0 [10,36,320,640]=true)
theorem d46CaseBudget_0_1 :
    d46CaseBudgetFast d46S0 [10,68,288,640]=10 := by decide +kernel
theorem d46Check_0_1 : d46Check d46S0 [10,68,288,640]=true :=
  d46CheckFast_eq d46S0 [10,68,288,640] ▸ (by decide +kernel : d46CheckFast d46S0 [10,68,288,640]=true)
theorem d46CaseBudget_0_2 :
    d46CaseBudgetFast d46S0 [10,132,288,576]=80 := by decide +kernel
theorem d46Check_0_2 : d46Check d46S0 [10,132,288,576]=true :=
  d46CheckFast_eq d46S0 [10,132,288,576] ▸ (by decide +kernel : d46CheckFast d46S0 [10,132,288,576]=true)
theorem d46CaseBudget_0_3 :
    d46CaseBudgetFast d46S0 [10,260,160,576]=135 := by decide +kernel
theorem d46Check_0_3 : d46Check d46S0 [10,260,160,576]=true :=
  d46CheckFast_eq d46S0 [10,260,160,576] ▸ (by decide +kernel : d46CheckFast d46S0 [10,260,160,576]=true)
theorem d46CaseBudget_0_4 :
    d46CaseBudgetFast d46S0 [10,260,544,192]=24 := by decide +kernel
theorem d46Check_0_4 : d46Check d46S0 [10,260,544,192]=true :=
  d46CheckFast_eq d46S0 [10,260,544,192] ▸ (by decide +kernel : d46CheckFast d46S0 [10,260,544,192]=true)
theorem d46CaseBudget_0_5 :
    d46CaseBudgetFast d46S0 [34,68,264,640]=117 := by decide +kernel
theorem d46Check_0_5 : d46Check d46S0 [34,68,264,640]=true :=
  d46CheckFast_eq d46S0 [34,68,264,640] ▸ (by decide +kernel : d46CheckFast d46S0 [34,68,264,640]=true)
theorem d46CaseBudget_0_6 :
    d46CaseBudgetFast d46S0 [34,132,264,576]=153 := by decide +kernel
theorem d46Check_0_6 : d46Check d46S0 [34,132,264,576]=true :=
  d46CheckFast_eq d46S0 [34,132,264,576] ▸ (by decide +kernel : d46CheckFast d46S0 [34,132,264,576]=true)
theorem d46CaseBudget_0_7 :
    d46CaseBudgetFast d46S0 [34,260,72,640]=45 := by decide +kernel
theorem d46Check_0_7 : d46Check d46S0 [34,260,72,640]=true :=
  d46CheckFast_eq d46S0 [34,260,72,640] ▸ (by decide +kernel : d46CheckFast d46S0 [34,260,72,640]=true)
end B51ThreeCommon
