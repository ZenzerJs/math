import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_0_0 :
    d17CaseBudgetFast d17S0 [10,48,320,640]=40 := by decide +kernel
theorem d17Check_0_0 : d17Check d17S0 [10,48,320,640]=true :=
  d17CheckFast_eq d17S0 [10,48,320,640] ▸ (by decide +kernel : d17CheckFast d17S0 [10,48,320,640]=true)
theorem d17CaseBudget_0_1 :
    d17CaseBudgetFast d17S0 [10,80,288,640]=16 := by decide +kernel
theorem d17Check_0_1 : d17Check d17S0 [10,80,288,640]=true :=
  d17CheckFast_eq d17S0 [10,80,288,640] ▸ (by decide +kernel : d17CheckFast d17S0 [10,80,288,640]=true)
theorem d17CaseBudget_0_2 :
    d17CaseBudgetFast d17S0 [10,144,288,576]=36 := by decide +kernel
theorem d17Check_0_2 : d17Check d17S0 [10,144,288,576]=true :=
  d17CheckFast_eq d17S0 [10,144,288,576] ▸ (by decide +kernel : d17CheckFast d17S0 [10,144,288,576]=true)
theorem d17CaseBudget_0_3 :
    d17CaseBudgetFast d17S0 [10,272,160,576]=8 := by decide +kernel
theorem d17Check_0_3 : d17Check d17S0 [10,272,160,576]=true :=
  d17CheckFast_eq d17S0 [10,272,160,576] ▸ (by decide +kernel : d17CheckFast d17S0 [10,272,160,576]=true)
theorem d17CaseBudget_0_4 :
    d17CaseBudgetFast d17S0 [18,40,320,640]=45 := by decide +kernel
theorem d17Check_0_4 : d17Check d17S0 [18,40,320,640]=true :=
  d17CheckFast_eq d17S0 [18,40,320,640] ▸ (by decide +kernel : d17CheckFast d17S0 [18,40,320,640]=true)
theorem d17CaseBudget_0_5 :
    d17CaseBudgetFast d17S0 [18,72,288,640]=2 := by decide +kernel
theorem d17Check_0_5 : d17Check d17S0 [18,72,288,640]=true :=
  d17CheckFast_eq d17S0 [18,72,288,640] ▸ (by decide +kernel : d17CheckFast d17S0 [18,72,288,640]=true)
theorem d17CaseBudget_0_6 :
    d17CaseBudgetFast d17S0 [18,136,288,576]=80 := by decide +kernel
theorem d17Check_0_6 : d17Check d17S0 [18,136,288,576]=true :=
  d17CheckFast_eq d17S0 [18,136,288,576] ▸ (by decide +kernel : d17CheckFast d17S0 [18,136,288,576]=true)
theorem d17CaseBudget_0_7 :
    d17CaseBudgetFast d17S0 [18,264,160,576]=0 := by decide +kernel
theorem d17Check_0_7 : d17Check d17S0 [18,264,160,576]=true :=
  d17CheckFast_eq d17S0 [18,264,160,576] ▸ (by decide +kernel : d17CheckFast d17S0 [18,264,160,576]=true)
end B51ThreeCommon
