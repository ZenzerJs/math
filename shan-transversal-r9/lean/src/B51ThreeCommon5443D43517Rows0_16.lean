import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_0_16 :
    d17CaseBudgetFast d17S0 [66,264,528,160]=9 := by decide +kernel
theorem d17Check_0_16 : d17Check d17S0 [66,264,528,160]=true :=
  d17CheckFast_eq d17S0 [66,264,528,160] ▸ (by decide +kernel : d17CheckFast d17S0 [66,264,528,160]=true)
theorem d17CaseBudget_0_17 :
    d17CaseBudgetFast d17S0 [130,40,272,576]=96 := by decide +kernel
theorem d17Check_0_17 : d17Check d17S0 [130,40,272,576]=true :=
  d17CheckFast_eq d17S0 [130,40,272,576] ▸ (by decide +kernel : d17CheckFast d17S0 [130,40,272,576]=true)
theorem d17CaseBudget_0_18 :
    d17CaseBudgetFast d17S0 [130,72,272,544]=9 := by decide +kernel
theorem d17Check_0_18 : d17Check d17S0 [130,72,272,544]=true :=
  d17CheckFast_eq d17S0 [130,72,272,544] ▸ (by decide +kernel : d17CheckFast d17S0 [130,72,272,544]=true)
theorem d17CaseBudget_0_19 :
    d17CaseBudgetFast d17S0 [130,264,48,576]=24 := by decide +kernel
theorem d17Check_0_19 : d17Check d17S0 [130,264,48,576]=true :=
  d17CheckFast_eq d17S0 [130,264,48,576] ▸ (by decide +kernel : d17CheckFast d17S0 [130,264,48,576]=true)
theorem d17CaseBudget_0_20 :
    d17CaseBudgetFast d17S0 [130,264,80,544]=6 := by decide +kernel
theorem d17Check_0_20 : d17Check d17S0 [130,264,80,544]=true :=
  d17CheckFast_eq d17S0 [130,264,80,544] ▸ (by decide +kernel : d17CheckFast d17S0 [130,264,80,544]=true)
theorem d17CaseBudget_0_21 :
    d17CaseBudgetFast d17S0 [258,40,80,640]=27 := by decide +kernel
theorem d17Check_0_21 : d17Check d17S0 [258,40,80,640]=true :=
  d17CheckFast_eq d17S0 [258,40,80,640] ▸ (by decide +kernel : d17CheckFast d17S0 [258,40,80,640]=true)
theorem d17CaseBudget_0_22 :
    d17CaseBudgetFast d17S0 [258,40,144,576]=4 := by decide +kernel
theorem d17Check_0_22 : d17Check d17S0 [258,40,144,576]=true :=
  d17CheckFast_eq d17S0 [258,40,144,576] ▸ (by decide +kernel : d17CheckFast d17S0 [258,40,144,576]=true)
theorem d17CaseBudget_0_23 :
    d17CaseBudgetFast d17S0 [258,72,48,640]=100 := by decide +kernel
theorem d17Check_0_23 : d17Check d17S0 [258,72,48,640]=true :=
  d17CheckFast_eq d17S0 [258,72,48,640] ▸ (by decide +kernel : d17CheckFast d17S0 [258,72,48,640]=true)
end B51ThreeCommon
