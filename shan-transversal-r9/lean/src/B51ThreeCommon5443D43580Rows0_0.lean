import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_0_0 :
    d43CaseBudgetFast d43S0 [10,48,320,640]=140 := by decide +kernel
theorem d43Check_0_0 : d43Check d43S0 [10,48,320,640]=true :=
  d43CheckFast_eq d43S0 [10,48,320,640] ▸ (by decide +kernel : d43CheckFast d43S0 [10,48,320,640]=true)
theorem d43CaseBudget_0_1 :
    d43CaseBudgetFast d43S0 [10,80,288,640]=8 := by decide +kernel
theorem d43Check_0_1 : d43Check d43S0 [10,80,288,640]=true :=
  d43CheckFast_eq d43S0 [10,80,288,640] ▸ (by decide +kernel : d43CheckFast d43S0 [10,80,288,640]=true)
theorem d43CaseBudget_0_2 :
    d43CaseBudgetFast d43S0 [10,144,288,576]=36 := by decide +kernel
theorem d43Check_0_2 : d43Check d43S0 [10,144,288,576]=true :=
  d43CheckFast_eq d43S0 [10,144,288,576] ▸ (by decide +kernel : d43CheckFast d43S0 [10,144,288,576]=true)
theorem d43CaseBudget_0_3 :
    d43CaseBudgetFast d43S0 [10,272,160,576]=36 := by decide +kernel
theorem d43Check_0_3 : d43Check d43S0 [10,272,160,576]=true :=
  d43CheckFast_eq d43S0 [10,272,160,576] ▸ (by decide +kernel : d43CheckFast d43S0 [10,272,160,576]=true)
theorem d43CaseBudget_0_4 :
    d43CaseBudgetFast d43S0 [18,40,320,640]=10 := by decide +kernel
theorem d43Check_0_4 : d43Check d43S0 [18,40,320,640]=true :=
  d43CheckFast_eq d43S0 [18,40,320,640] ▸ (by decide +kernel : d43CheckFast d43S0 [18,40,320,640]=true)
theorem d43CaseBudget_0_5 :
    d43CaseBudgetFast d43S0 [18,72,288,640]=2 := by decide +kernel
theorem d43Check_0_5 : d43Check d43S0 [18,72,288,640]=true :=
  d43CheckFast_eq d43S0 [18,72,288,640] ▸ (by decide +kernel : d43CheckFast d43S0 [18,72,288,640]=true)
theorem d43CaseBudget_0_6 :
    d43CaseBudgetFast d43S0 [18,136,288,576]=60 := by decide +kernel
theorem d43Check_0_6 : d43Check d43S0 [18,136,288,576]=true :=
  d43CheckFast_eq d43S0 [18,136,288,576] ▸ (by decide +kernel : d43CheckFast d43S0 [18,136,288,576]=true)
theorem d43CaseBudget_0_7 :
    d43CaseBudgetFast d43S0 [18,264,160,576]=5 := by decide +kernel
theorem d43Check_0_7 : d43Check d43S0 [18,264,160,576]=true :=
  d43CheckFast_eq d43S0 [18,264,160,576] ▸ (by decide +kernel : d43CheckFast d43S0 [18,264,160,576]=true)
end B51ThreeCommon
