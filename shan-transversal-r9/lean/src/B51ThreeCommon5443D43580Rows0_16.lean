import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_0_16 :
    d43CaseBudgetFast d43S0 [66,264,528,160]=12 := by decide +kernel
theorem d43Check_0_16 : d43Check d43S0 [66,264,528,160]=true :=
  d43CheckFast_eq d43S0 [66,264,528,160] ▸ (by decide +kernel : d43CheckFast d43S0 [66,264,528,160]=true)
theorem d43CaseBudget_0_17 :
    d43CaseBudgetFast d43S0 [130,40,272,576]=72 := by decide +kernel
theorem d43Check_0_17 : d43Check d43S0 [130,40,272,576]=true :=
  d43CheckFast_eq d43S0 [130,40,272,576] ▸ (by decide +kernel : d43CheckFast d43S0 [130,40,272,576]=true)
theorem d43CaseBudget_0_18 :
    d43CaseBudgetFast d43S0 [130,72,272,544]=9 := by decide +kernel
theorem d43Check_0_18 : d43Check d43S0 [130,72,272,544]=true :=
  d43CheckFast_eq d43S0 [130,72,272,544] ▸ (by decide +kernel : d43CheckFast d43S0 [130,72,272,544]=true)
theorem d43CaseBudget_0_19 :
    d43CaseBudgetFast d43S0 [130,264,48,576]=72 := by decide +kernel
theorem d43Check_0_19 : d43Check d43S0 [130,264,48,576]=true :=
  d43CheckFast_eq d43S0 [130,264,48,576] ▸ (by decide +kernel : d43CheckFast d43S0 [130,264,48,576]=true)
theorem d43CaseBudget_0_20 :
    d43CaseBudgetFast d43S0 [130,264,80,544]=6 := by decide +kernel
theorem d43Check_0_20 : d43Check d43S0 [130,264,80,544]=true :=
  d43CheckFast_eq d43S0 [130,264,80,544] ▸ (by decide +kernel : d43CheckFast d43S0 [130,264,80,544]=true)
theorem d43CaseBudget_0_21 :
    d43CaseBudgetFast d43S0 [258,40,80,640]=27 := by decide +kernel
theorem d43Check_0_21 : d43Check d43S0 [258,40,80,640]=true :=
  d43CheckFast_eq d43S0 [258,40,80,640] ▸ (by decide +kernel : d43CheckFast d43S0 [258,40,80,640]=true)
theorem d43CaseBudget_0_22 :
    d43CaseBudgetFast d43S0 [258,40,144,576]=4 := by decide +kernel
theorem d43Check_0_22 : d43Check d43S0 [258,40,144,576]=true :=
  d43CheckFast_eq d43S0 [258,40,144,576] ▸ (by decide +kernel : d43CheckFast d43S0 [258,40,144,576]=true)
theorem d43CaseBudget_0_23 :
    d43CaseBudgetFast d43S0 [258,72,48,640]=120 := by decide +kernel
theorem d43Check_0_23 : d43Check d43S0 [258,72,48,640]=true :=
  d43CheckFast_eq d43S0 [258,72,48,640] ▸ (by decide +kernel : d43CheckFast d43S0 [258,72,48,640]=true)
end B51ThreeCommon
