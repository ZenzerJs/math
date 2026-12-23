import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_0_24 :
    d17CaseBudgetFast d17S0 [258,72,144,544]=0 := by decide +kernel
theorem d17Check_0_24 : d17Check d17S0 [258,72,144,544]=true :=
  d17CheckFast_eq d17S0 [258,72,144,544] ▸ (by decide +kernel : d17CheckFast d17S0 [258,72,144,544]=true)
theorem d17CaseBudget_0_25 :
    d17CaseBudgetFast d17S0 [258,72,528,160]=1 := by decide +kernel
theorem d17Check_0_25 : d17Check d17S0 [258,72,528,160]=true :=
  d17CheckFast_eq d17S0 [258,72,528,160] ▸ (by decide +kernel : d17CheckFast d17S0 [258,72,528,160]=true)
theorem d17CaseBudget_0_26 :
    d17CaseBudgetFast d17S0 [258,136,48,576]=0 := by decide +kernel
theorem d17Check_0_26 : d17Check d17S0 [258,136,48,576]=true :=
  d17CheckFast_eq d17S0 [258,136,48,576] ▸ (by decide +kernel : d17CheckFast d17S0 [258,136,48,576]=true)
theorem d17CaseBudget_0_27 :
    d17CaseBudgetFast d17S0 [258,136,80,544]=24 := by decide +kernel
theorem d17Check_0_27 : d17Check d17S0 [258,136,80,544]=true :=
  d17CheckFast_eq d17S0 [258,136,80,544] ▸ (by decide +kernel : d17CheckFast d17S0 [258,136,80,544]=true)
theorem d17CaseBudget_0_28 :
    d17CaseBudgetFast d17S0 [258,520,80,160]=3 := by decide +kernel
theorem d17Check_0_28 : d17Check d17S0 [258,520,80,160]=true :=
  d17CheckFast_eq d17S0 [258,520,80,160] ▸ (by decide +kernel : d17CheckFast d17S0 [258,520,80,160]=true)
end B51ThreeCommon
