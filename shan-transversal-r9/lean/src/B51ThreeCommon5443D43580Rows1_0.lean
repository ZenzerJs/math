import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_1_0 :
    d43CaseBudgetFast d43S1 [10,48,320,640]=6 := by decide +kernel
theorem d43Check_1_0 : d43Check d43S1 [10,48,320,640]=true :=
  d43CheckFast_eq d43S1 [10,48,320,640] ▸ (by decide +kernel : d43CheckFast d43S1 [10,48,320,640]=true)
theorem d43CaseBudget_1_1 :
    d43CaseBudgetFast d43S1 [10,144,288,576]=4 := by decide +kernel
theorem d43Check_1_1 : d43Check d43S1 [10,144,288,576]=true :=
  d43CheckFast_eq d43S1 [10,144,288,576] ▸ (by decide +kernel : d43CheckFast d43S1 [10,144,288,576]=true)
theorem d43CaseBudget_1_2 :
    d43CaseBudgetFast d43S1 [10,272,160,576]=21 := by decide +kernel
theorem d43Check_1_2 : d43Check d43S1 [10,272,160,576]=true :=
  d43CheckFast_eq d43S1 [10,272,160,576] ▸ (by decide +kernel : d43CheckFast d43S1 [10,272,160,576]=true)
theorem d43CaseBudget_1_3 :
    d43CaseBudgetFast d43S1 [10,272,544,192]=5 := by decide +kernel
theorem d43Check_1_3 : d43Check d43S1 [10,272,544,192]=true :=
  d43CheckFast_eq d43S1 [10,272,544,192] ▸ (by decide +kernel : d43CheckFast d43S1 [10,272,544,192]=true)
theorem d43CaseBudget_1_4 :
    d43CaseBudgetFast d43S1 [18,40,320,640]=24 := by decide +kernel
theorem d43Check_1_4 : d43Check d43S1 [18,40,320,640]=true :=
  d43CheckFast_eq d43S1 [18,40,320,640] ▸ (by decide +kernel : d43CheckFast d43S1 [18,40,320,640]=true)
theorem d43CaseBudget_1_5 :
    d43CaseBudgetFast d43S1 [18,72,288,640]=12 := by decide +kernel
theorem d43Check_1_5 : d43Check d43S1 [18,72,288,640]=true :=
  d43CheckFast_eq d43S1 [18,72,288,640] ▸ (by decide +kernel : d43CheckFast d43S1 [18,72,288,640]=true)
theorem d43CaseBudget_1_6 :
    d43CaseBudgetFast d43S1 [18,136,288,576]=50 := by decide +kernel
theorem d43Check_1_6 : d43Check d43S1 [18,136,288,576]=true :=
  d43CheckFast_eq d43S1 [18,136,288,576] ▸ (by decide +kernel : d43CheckFast d43S1 [18,136,288,576]=true)
theorem d43CaseBudget_1_7 :
    d43CaseBudgetFast d43S1 [18,264,160,576]=18 := by decide +kernel
theorem d43Check_1_7 : d43Check d43S1 [18,264,160,576]=true :=
  d43CheckFast_eq d43S1 [18,264,160,576] ▸ (by decide +kernel : d43CheckFast d43S1 [18,264,160,576]=true)
end B51ThreeCommon
