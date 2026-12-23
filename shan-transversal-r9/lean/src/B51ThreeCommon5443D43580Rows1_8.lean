import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_1_8 :
    d43CaseBudgetFast d43S1 [18,264,544,192]=3 := by decide +kernel
theorem d43Check_1_8 : d43Check d43S1 [18,264,544,192]=true :=
  d43CheckFast_eq d43S1 [18,264,544,192] ▸ (by decide +kernel : d43CheckFast d43S1 [18,264,544,192]=true)
theorem d43CaseBudget_1_9 :
    d43CaseBudgetFast d43S1 [130,40,272,576]=0 := by decide +kernel
theorem d43Check_1_9 : d43Check d43S1 [130,40,272,576]=true :=
  d43CheckFast_eq d43S1 [130,40,272,576] ▸ (by decide +kernel : d43CheckFast d43S1 [130,40,272,576]=true)
theorem d43CaseBudget_1_10 :
    d43CaseBudgetFast d43S1 [130,72,272,544]=0 := by decide +kernel
theorem d43Check_1_10 : d43Check d43S1 [130,72,272,544]=true :=
  d43CheckFast_eq d43S1 [130,72,272,544] ▸ (by decide +kernel : d43CheckFast d43S1 [130,72,272,544]=true)
theorem d43CaseBudget_1_11 :
    d43CaseBudgetFast d43S1 [258,40,144,576]=30 := by decide +kernel
theorem d43Check_1_11 : d43Check d43S1 [258,40,144,576]=true :=
  d43CheckFast_eq d43S1 [258,40,144,576] ▸ (by decide +kernel : d43CheckFast d43S1 [258,40,144,576]=true)
theorem d43CaseBudget_1_12 :
    d43CaseBudgetFast d43S1 [258,72,48,640]=0 := by decide +kernel
theorem d43Check_1_12 : d43Check d43S1 [258,72,48,640]=true :=
  d43CheckFast_eq d43S1 [258,72,48,640] ▸ (by decide +kernel : d43CheckFast d43S1 [258,72,48,640]=true)
theorem d43CaseBudget_1_13 :
    d43CaseBudgetFast d43S1 [258,72,144,544]=0 := by decide +kernel
theorem d43Check_1_13 : d43Check d43S1 [258,72,144,544]=true :=
  d43CheckFast_eq d43S1 [258,72,144,544] ▸ (by decide +kernel : d43CheckFast d43S1 [258,72,144,544]=true)
theorem d43CaseBudget_1_14 :
    d43CaseBudgetFast d43S1 [258,72,528,160]=100 := by decide +kernel
theorem d43Check_1_14 : d43Check d43S1 [258,72,528,160]=true :=
  d43CheckFast_eq d43S1 [258,72,528,160] ▸ (by decide +kernel : d43CheckFast d43S1 [258,72,528,160]=true)
end B51ThreeCommon
