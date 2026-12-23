import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_0_8 :
    d17CaseBudgetFast d17S0 [34,72,272,640]=16 := by decide +kernel
theorem d17Check_0_8 : d17Check d17S0 [34,72,272,640]=true :=
  d17CheckFast_eq d17S0 [34,72,272,640] ▸ (by decide +kernel : d17CheckFast d17S0 [34,72,272,640]=true)
theorem d17CaseBudget_0_9 :
    d17CaseBudgetFast d17S0 [34,136,272,576]=24 := by decide +kernel
theorem d17Check_0_9 : d17Check d17S0 [34,136,272,576]=true :=
  d17CheckFast_eq d17S0 [34,136,272,576] ▸ (by decide +kernel : d17CheckFast d17S0 [34,136,272,576]=true)
theorem d17CaseBudget_0_10 :
    d17CaseBudgetFast d17S0 [34,264,80,640]=6 := by decide +kernel
theorem d17Check_0_10 : d17Check d17S0 [34,264,80,640]=true :=
  d17CheckFast_eq d17S0 [34,264,80,640] ▸ (by decide +kernel : d17CheckFast d17S0 [34,264,80,640]=true)
theorem d17CaseBudget_0_11 :
    d17CaseBudgetFast d17S0 [34,264,144,576]=6 := by decide +kernel
theorem d17Check_0_11 : d17Check d17S0 [34,264,144,576]=true :=
  d17CheckFast_eq d17S0 [34,264,144,576] ▸ (by decide +kernel : d17CheckFast d17S0 [34,264,144,576]=true)
theorem d17CaseBudget_0_12 :
    d17CaseBudgetFast d17S0 [66,40,272,640]=70 := by decide +kernel
theorem d17Check_0_12 : d17Check d17S0 [66,40,272,640]=true :=
  d17CheckFast_eq d17S0 [66,40,272,640] ▸ (by decide +kernel : d17CheckFast d17S0 [66,40,272,640]=true)
theorem d17CaseBudget_0_13 :
    d17CaseBudgetFast d17S0 [66,136,272,544]=36 := by decide +kernel
theorem d17Check_0_13 : d17Check d17S0 [66,136,272,544]=true :=
  d17CheckFast_eq d17S0 [66,136,272,544] ▸ (by decide +kernel : d17CheckFast d17S0 [66,136,272,544]=true)
theorem d17CaseBudget_0_14 :
    d17CaseBudgetFast d17S0 [66,264,48,640]=8 := by decide +kernel
theorem d17Check_0_14 : d17Check d17S0 [66,264,48,640]=true :=
  d17CheckFast_eq d17S0 [66,264,48,640] ▸ (by decide +kernel : d17CheckFast d17S0 [66,264,48,640]=true)
theorem d17CaseBudget_0_15 :
    d17CaseBudgetFast d17S0 [66,264,144,544]=6 := by decide +kernel
theorem d17Check_0_15 : d17Check d17S0 [66,264,144,544]=true :=
  d17CheckFast_eq d17S0 [66,264,144,544] ▸ (by decide +kernel : d17CheckFast d17S0 [66,264,144,544]=true)
end B51ThreeCommon
