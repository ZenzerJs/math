import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_2_24 :
    d17CaseBudgetFast d17S2 [258,72,144,544]=0 := by decide +kernel
theorem d17Check_2_24 : d17Check d17S2 [258,72,144,544]=true :=
  d17CheckFast_eq d17S2 [258,72,144,544] ▸ (by decide +kernel : d17CheckFast d17S2 [258,72,144,544]=true)
theorem d17CaseBudget_2_25 :
    d17CaseBudgetFast d17S2 [258,72,528,160]=60 := by decide +kernel
theorem d17Check_2_25 : d17Check d17S2 [258,72,528,160]=true :=
  d17CheckFast_eq d17S2 [258,72,528,160] ▸ (by decide +kernel : d17CheckFast d17S2 [258,72,528,160]=true)
theorem d17CaseBudget_2_26 :
    d17CaseBudgetFast d17S2 [258,136,48,576]=100 := by decide +kernel
theorem d17Check_2_26 : d17Check d17S2 [258,136,48,576]=true :=
  d17CheckFast_eq d17S2 [258,136,48,576] ▸ (by decide +kernel : d17CheckFast d17S2 [258,136,48,576]=true)
theorem d17CaseBudget_2_27 :
    d17CaseBudgetFast d17S2 [258,520,48,192]=0 := by decide +kernel
theorem d17Check_2_27 : d17Check d17S2 [258,520,48,192]=true :=
  d17CheckFast_eq d17S2 [258,520,48,192] ▸ (by decide +kernel : d17CheckFast d17S2 [258,520,48,192]=true)
end B51ThreeCommon
