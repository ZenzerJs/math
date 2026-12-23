import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_2_24 :
    d43CaseBudgetFast d43S2 [258,40,528,192]=105 := by decide +kernel
theorem d43Check_2_24 : d43Check d43S2 [258,40,528,192]=true :=
  d43CheckFast_eq d43S2 [258,40,528,192] ▸ (by decide +kernel : d43CheckFast d43S2 [258,40,528,192]=true)
theorem d43CaseBudget_2_25 :
    d43CaseBudgetFast d43S2 [258,72,48,640]=0 := by decide +kernel
theorem d43Check_2_25 : d43Check d43S2 [258,72,48,640]=true :=
  d43CheckFast_eq d43S2 [258,72,48,640] ▸ (by decide +kernel : d43CheckFast d43S2 [258,72,48,640]=true)
theorem d43CaseBudget_2_26 :
    d43CaseBudgetFast d43S2 [258,72,144,544]=8 := by decide +kernel
theorem d43Check_2_26 : d43Check d43S2 [258,72,144,544]=true :=
  d43CheckFast_eq d43S2 [258,72,144,544] ▸ (by decide +kernel : d43CheckFast d43S2 [258,72,144,544]=true)
theorem d43CaseBudget_2_27 :
    d43CaseBudgetFast d43S2 [258,72,528,160]=180 := by decide +kernel
theorem d43Check_2_27 : d43Check d43S2 [258,72,528,160]=true :=
  d43CheckFast_eq d43S2 [258,72,528,160] ▸ (by decide +kernel : d43CheckFast d43S2 [258,72,528,160]=true)
theorem d43CaseBudget_2_28 :
    d43CaseBudgetFast d43S2 [258,136,80,544]=16 := by decide +kernel
theorem d43Check_2_28 : d43Check d43S2 [258,136,80,544]=true :=
  d43CheckFast_eq d43S2 [258,136,80,544] ▸ (by decide +kernel : d43CheckFast d43S2 [258,136,80,544]=true)
theorem d43CaseBudget_2_29 :
    d43CaseBudgetFast d43S2 [258,520,48,192]=48 := by decide +kernel
theorem d43Check_2_29 : d43Check d43S2 [258,520,48,192]=true :=
  d43CheckFast_eq d43S2 [258,520,48,192] ▸ (by decide +kernel : d43CheckFast d43S2 [258,520,48,192]=true)
theorem d43CaseBudget_2_30 :
    d43CaseBudgetFast d43S2 [258,520,80,160]=126 := by decide +kernel
theorem d43Check_2_30 : d43Check d43S2 [258,520,80,160]=true :=
  d43CheckFast_eq d43S2 [258,520,80,160] ▸ (by decide +kernel : d43CheckFast d43S2 [258,520,80,160]=true)
end B51ThreeCommon
