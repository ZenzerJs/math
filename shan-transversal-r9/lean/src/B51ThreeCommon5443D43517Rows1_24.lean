import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_1_24 :
    d17CaseBudgetFast d17S1 [258,72,528,160]=80 := by decide +kernel
theorem d17Check_1_24 : d17Check d17S1 [258,72,528,160]=true :=
  d17CheckFast_eq d17S1 [258,72,528,160] ▸ (by decide +kernel : d17CheckFast d17S1 [258,72,528,160]=true)
theorem d17CaseBudget_1_25 :
    d17CaseBudgetFast d17S1 [258,136,48,576]=0 := by decide +kernel
theorem d17Check_1_25 : d17Check d17S1 [258,136,48,576]=true :=
  d17CheckFast_eq d17S1 [258,136,48,576] ▸ (by decide +kernel : d17CheckFast d17S1 [258,136,48,576]=true)
theorem d17CaseBudget_1_26 :
    d17CaseBudgetFast d17S1 [258,136,80,544]=3 := by decide +kernel
theorem d17Check_1_26 : d17Check d17S1 [258,136,80,544]=true :=
  d17CheckFast_eq d17S1 [258,136,80,544] ▸ (by decide +kernel : d17CheckFast d17S1 [258,136,80,544]=true)
theorem d17CaseBudget_1_27 :
    d17CaseBudgetFast d17S1 [258,520,48,192]=0 := by decide +kernel
theorem d17Check_1_27 : d17Check d17S1 [258,520,48,192]=true :=
  d17CheckFast_eq d17S1 [258,520,48,192] ▸ (by decide +kernel : d17CheckFast d17S1 [258,520,48,192]=true)
theorem d17CaseBudget_1_28 :
    d17CaseBudgetFast d17S1 [258,520,80,160]=24 := by decide +kernel
theorem d17Check_1_28 : d17Check d17S1 [258,520,80,160]=true :=
  d17CheckFast_eq d17S1 [258,520,80,160] ▸ (by decide +kernel : d17CheckFast d17S1 [258,520,80,160]=true)
end B51ThreeCommon
