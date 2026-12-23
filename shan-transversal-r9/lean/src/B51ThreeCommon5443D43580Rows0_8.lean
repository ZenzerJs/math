import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_0_8 :
    d43CaseBudgetFast d43S0 [34,72,272,640]=24 := by decide +kernel
theorem d43Check_0_8 : d43Check d43S0 [34,72,272,640]=true :=
  d43CheckFast_eq d43S0 [34,72,272,640] ▸ (by decide +kernel : d43CheckFast d43S0 [34,72,272,640]=true)
theorem d43CaseBudget_0_9 :
    d43CaseBudgetFast d43S0 [34,136,272,576]=32 := by decide +kernel
theorem d43Check_0_9 : d43Check d43S0 [34,136,272,576]=true :=
  d43CheckFast_eq d43S0 [34,136,272,576] ▸ (by decide +kernel : d43CheckFast d43S0 [34,136,272,576]=true)
theorem d43CaseBudget_0_10 :
    d43CaseBudgetFast d43S0 [34,264,80,640]=0 := by decide +kernel
theorem d43Check_0_10 : d43Check d43S0 [34,264,80,640]=true :=
  d43CheckFast_eq d43S0 [34,264,80,640] ▸ (by decide +kernel : d43CheckFast d43S0 [34,264,80,640]=true)
theorem d43CaseBudget_0_11 :
    d43CaseBudgetFast d43S0 [34,264,144,576]=12 := by decide +kernel
theorem d43Check_0_11 : d43Check d43S0 [34,264,144,576]=true :=
  d43CheckFast_eq d43S0 [34,264,144,576] ▸ (by decide +kernel : d43CheckFast d43S0 [34,264,144,576]=true)
theorem d43CaseBudget_0_12 :
    d43CaseBudgetFast d43S0 [66,40,272,640]=50 := by decide +kernel
theorem d43Check_0_12 : d43Check d43S0 [66,40,272,640]=true :=
  d43CheckFast_eq d43S0 [66,40,272,640] ▸ (by decide +kernel : d43CheckFast d43S0 [66,40,272,640]=true)
theorem d43CaseBudget_0_13 :
    d43CaseBudgetFast d43S0 [66,136,272,544]=24 := by decide +kernel
theorem d43Check_0_13 : d43Check d43S0 [66,136,272,544]=true :=
  d43CheckFast_eq d43S0 [66,136,272,544] ▸ (by decide +kernel : d43CheckFast d43S0 [66,136,272,544]=true)
theorem d43CaseBudget_0_14 :
    d43CaseBudgetFast d43S0 [66,264,48,640]=8 := by decide +kernel
theorem d43Check_0_14 : d43Check d43S0 [66,264,48,640]=true :=
  d43CheckFast_eq d43S0 [66,264,48,640] ▸ (by decide +kernel : d43CheckFast d43S0 [66,264,48,640]=true)
theorem d43CaseBudget_0_15 :
    d43CaseBudgetFast d43S0 [66,264,144,544]=3 := by decide +kernel
theorem d43Check_0_15 : d43Check d43S0 [66,264,144,544]=true :=
  d43CheckFast_eq d43S0 [66,264,144,544] ▸ (by decide +kernel : d43CheckFast d43S0 [66,264,144,544]=true)
end B51ThreeCommon
