import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_2_16 :
    d17CaseBudgetFast d17S2 [66,264,144,544]=3 := by decide +kernel
theorem d17Check_2_16 : d17Check d17S2 [66,264,144,544]=true :=
  d17CheckFast_eq d17S2 [66,264,144,544] ▸ (by decide +kernel : d17CheckFast d17S2 [66,264,144,544]=true)
theorem d17CaseBudget_2_17 :
    d17CaseBudgetFast d17S2 [66,264,528,160]=50 := by decide +kernel
theorem d17Check_2_17 : d17Check d17S2 [66,264,528,160]=true :=
  d17CheckFast_eq d17S2 [66,264,528,160] ▸ (by decide +kernel : d17CheckFast d17S2 [66,264,528,160]=true)
theorem d17CaseBudget_2_18 :
    d17CaseBudgetFast d17S2 [130,40,272,576]=12 := by decide +kernel
theorem d17Check_2_18 : d17Check d17S2 [130,40,272,576]=true :=
  d17CheckFast_eq d17S2 [130,40,272,576] ▸ (by decide +kernel : d17CheckFast d17S2 [130,40,272,576]=true)
theorem d17CaseBudget_2_19 :
    d17CaseBudgetFast d17S2 [130,72,272,544]=0 := by decide +kernel
theorem d17Check_2_19 : d17Check d17S2 [130,72,272,544]=true :=
  d17CheckFast_eq d17S2 [130,72,272,544] ▸ (by decide +kernel : d17CheckFast d17S2 [130,72,272,544]=true)
theorem d17CaseBudget_2_20 :
    d17CaseBudgetFast d17S2 [130,264,48,576]=3 := by decide +kernel
theorem d17Check_2_20 : d17Check d17S2 [130,264,48,576]=true :=
  d17CheckFast_eq d17S2 [130,264,48,576] ▸ (by decide +kernel : d17CheckFast d17S2 [130,264,48,576]=true)
theorem d17CaseBudget_2_21 :
    d17CaseBudgetFast d17S2 [258,40,144,576]=30 := by decide +kernel
theorem d17Check_2_21 : d17Check d17S2 [258,40,144,576]=true :=
  d17CheckFast_eq d17S2 [258,40,144,576] ▸ (by decide +kernel : d17CheckFast d17S2 [258,40,144,576]=true)
theorem d17CaseBudget_2_22 :
    d17CaseBudgetFast d17S2 [258,40,528,192]=50 := by decide +kernel
theorem d17Check_2_22 : d17Check d17S2 [258,40,528,192]=true :=
  d17CheckFast_eq d17S2 [258,40,528,192] ▸ (by decide +kernel : d17CheckFast d17S2 [258,40,528,192]=true)
theorem d17CaseBudget_2_23 :
    d17CaseBudgetFast d17S2 [258,72,48,640]=0 := by decide +kernel
theorem d17Check_2_23 : d17Check d17S2 [258,72,48,640]=true :=
  d17CheckFast_eq d17S2 [258,72,48,640] ▸ (by decide +kernel : d17CheckFast d17S2 [258,72,48,640]=true)
end B51ThreeCommon
