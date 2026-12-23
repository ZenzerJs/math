import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_2_0 :
    d17CaseBudgetFast d17S2 [10,48,320,640]=8 := by decide +kernel
theorem d17Check_2_0 : d17Check d17S2 [10,48,320,640]=true :=
  d17CheckFast_eq d17S2 [10,48,320,640] ▸ (by decide +kernel : d17CheckFast d17S2 [10,48,320,640]=true)
theorem d17CaseBudget_2_1 :
    d17CaseBudgetFast d17S2 [10,144,288,576]=4 := by decide +kernel
theorem d17Check_2_1 : d17Check d17S2 [10,144,288,576]=true :=
  d17CheckFast_eq d17S2 [10,144,288,576] ▸ (by decide +kernel : d17CheckFast d17S2 [10,144,288,576]=true)
theorem d17CaseBudget_2_2 :
    d17CaseBudgetFast d17S2 [10,272,160,576]=14 := by decide +kernel
theorem d17Check_2_2 : d17Check d17S2 [10,272,160,576]=true :=
  d17CheckFast_eq d17S2 [10,272,160,576] ▸ (by decide +kernel : d17CheckFast d17S2 [10,272,160,576]=true)
theorem d17CaseBudget_2_3 :
    d17CaseBudgetFast d17S2 [10,272,544,192]=10 := by decide +kernel
theorem d17Check_2_3 : d17Check d17S2 [10,272,544,192]=true :=
  d17CheckFast_eq d17S2 [10,272,544,192] ▸ (by decide +kernel : d17CheckFast d17S2 [10,272,544,192]=true)
theorem d17CaseBudget_2_4 :
    d17CaseBudgetFast d17S2 [18,40,320,640]=24 := by decide +kernel
theorem d17Check_2_4 : d17Check d17S2 [18,40,320,640]=true :=
  d17CheckFast_eq d17S2 [18,40,320,640] ▸ (by decide +kernel : d17CheckFast d17S2 [18,40,320,640]=true)
theorem d17CaseBudget_2_5 :
    d17CaseBudgetFast d17S2 [18,72,288,640]=12 := by decide +kernel
theorem d17Check_2_5 : d17Check d17S2 [18,72,288,640]=true :=
  d17CheckFast_eq d17S2 [18,72,288,640] ▸ (by decide +kernel : d17CheckFast d17S2 [18,72,288,640]=true)
theorem d17CaseBudget_2_6 :
    d17CaseBudgetFast d17S2 [18,136,288,576]=20 := by decide +kernel
theorem d17Check_2_6 : d17Check d17S2 [18,136,288,576]=true :=
  d17CheckFast_eq d17S2 [18,136,288,576] ▸ (by decide +kernel : d17CheckFast d17S2 [18,136,288,576]=true)
theorem d17CaseBudget_2_7 :
    d17CaseBudgetFast d17S2 [18,264,160,576]=6 := by decide +kernel
theorem d17Check_2_7 : d17Check d17S2 [18,264,160,576]=true :=
  d17CheckFast_eq d17S2 [18,264,160,576] ▸ (by decide +kernel : d17CheckFast d17S2 [18,264,160,576]=true)
end B51ThreeCommon
