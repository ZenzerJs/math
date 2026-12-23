import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_1_0 :
    d17CaseBudgetFast d17S1 [10,48,320,640]=8 := by decide +kernel
theorem d17Check_1_0 : d17Check d17S1 [10,48,320,640]=true :=
  d17CheckFast_eq d17S1 [10,48,320,640] ▸ (by decide +kernel : d17CheckFast d17S1 [10,48,320,640]=true)
theorem d17CaseBudget_1_1 :
    d17CaseBudgetFast d17S1 [10,80,288,640]=6 := by decide +kernel
theorem d17Check_1_1 : d17Check d17S1 [10,80,288,640]=true :=
  d17CheckFast_eq d17S1 [10,80,288,640] ▸ (by decide +kernel : d17CheckFast d17S1 [10,80,288,640]=true)
theorem d17CaseBudget_1_2 :
    d17CaseBudgetFast d17S1 [10,272,160,576]=24 := by decide +kernel
theorem d17Check_1_2 : d17Check d17S1 [10,272,160,576]=true :=
  d17CheckFast_eq d17S1 [10,272,160,576] ▸ (by decide +kernel : d17CheckFast d17S1 [10,272,160,576]=true)
theorem d17CaseBudget_1_3 :
    d17CaseBudgetFast d17S1 [10,272,544,192]=6 := by decide +kernel
theorem d17Check_1_3 : d17Check d17S1 [10,272,544,192]=true :=
  d17CheckFast_eq d17S1 [10,272,544,192] ▸ (by decide +kernel : d17CheckFast d17S1 [10,272,544,192]=true)
theorem d17CaseBudget_1_4 :
    d17CaseBudgetFast d17S1 [18,40,320,640]=30 := by decide +kernel
theorem d17Check_1_4 : d17Check d17S1 [18,40,320,640]=true :=
  d17CheckFast_eq d17S1 [18,40,320,640] ▸ (by decide +kernel : d17CheckFast d17S1 [18,40,320,640]=true)
theorem d17CaseBudget_1_5 :
    d17CaseBudgetFast d17S1 [18,72,288,640]=8 := by decide +kernel
theorem d17Check_1_5 : d17Check d17S1 [18,72,288,640]=true :=
  d17CheckFast_eq d17S1 [18,72,288,640] ▸ (by decide +kernel : d17CheckFast d17S1 [18,72,288,640]=true)
theorem d17CaseBudget_1_6 :
    d17CaseBudgetFast d17S1 [18,136,288,576]=6 := by decide +kernel
theorem d17Check_1_6 : d17Check d17S1 [18,136,288,576]=true :=
  d17CheckFast_eq d17S1 [18,136,288,576] ▸ (by decide +kernel : d17CheckFast d17S1 [18,136,288,576]=true)
theorem d17CaseBudget_1_7 :
    d17CaseBudgetFast d17S1 [18,264,160,576]=18 := by decide +kernel
theorem d17Check_1_7 : d17Check d17S1 [18,264,160,576]=true :=
  d17CheckFast_eq d17S1 [18,264,160,576] ▸ (by decide +kernel : d17CheckFast d17S1 [18,264,160,576]=true)
end B51ThreeCommon
