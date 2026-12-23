import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_1_16 :
    d17CaseBudgetFast d17S1 [66,264,528,160]=20 := by decide +kernel
theorem d17Check_1_16 : d17Check d17S1 [66,264,528,160]=true :=
  d17CheckFast_eq d17S1 [66,264,528,160] ▸ (by decide +kernel : d17CheckFast d17S1 [66,264,528,160]=true)
theorem d17CaseBudget_1_17 :
    d17CaseBudgetFast d17S1 [130,40,272,576]=60 := by decide +kernel
theorem d17Check_1_17 : d17Check d17S1 [130,40,272,576]=true :=
  d17CheckFast_eq d17S1 [130,40,272,576] ▸ (by decide +kernel : d17CheckFast d17S1 [130,40,272,576]=true)
theorem d17CaseBudget_1_18 :
    d17CaseBudgetFast d17S1 [130,72,272,544]=48 := by decide +kernel
theorem d17Check_1_18 : d17Check d17S1 [130,72,272,544]=true :=
  d17CheckFast_eq d17S1 [130,72,272,544] ▸ (by decide +kernel : d17CheckFast d17S1 [130,72,272,544]=true)
theorem d17CaseBudget_1_19 :
    d17CaseBudgetFast d17S1 [130,264,48,576]=6 := by decide +kernel
theorem d17Check_1_19 : d17Check d17S1 [130,264,48,576]=true :=
  d17CheckFast_eq d17S1 [130,264,48,576] ▸ (by decide +kernel : d17CheckFast d17S1 [130,264,48,576]=true)
theorem d17CaseBudget_1_20 :
    d17CaseBudgetFast d17S1 [130,264,80,544]=3 := by decide +kernel
theorem d17Check_1_20 : d17Check d17S1 [130,264,80,544]=true :=
  d17CheckFast_eq d17S1 [130,264,80,544] ▸ (by decide +kernel : d17CheckFast d17S1 [130,264,80,544]=true)
theorem d17CaseBudget_1_21 :
    d17CaseBudgetFast d17S1 [258,40,80,640]=9 := by decide +kernel
theorem d17Check_1_21 : d17Check d17S1 [258,40,80,640]=true :=
  d17CheckFast_eq d17S1 [258,40,80,640] ▸ (by decide +kernel : d17CheckFast d17S1 [258,40,80,640]=true)
theorem d17CaseBudget_1_22 :
    d17CaseBudgetFast d17S1 [258,40,528,192]=4 := by decide +kernel
theorem d17Check_1_22 : d17Check d17S1 [258,40,528,192]=true :=
  d17CheckFast_eq d17S1 [258,40,528,192] ▸ (by decide +kernel : d17CheckFast d17S1 [258,40,528,192]=true)
theorem d17CaseBudget_1_23 :
    d17CaseBudgetFast d17S1 [258,72,48,640]=80 := by decide +kernel
theorem d17Check_1_23 : d17Check d17S1 [258,72,48,640]=true :=
  d17CheckFast_eq d17S1 [258,72,48,640] ▸ (by decide +kernel : d17CheckFast d17S1 [258,72,48,640]=true)
end B51ThreeCommon
