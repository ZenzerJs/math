import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_2_16 :
    d43CaseBudgetFast d43S2 [18,520,288,192]=48 := by decide +kernel
theorem d43Check_2_16 : d43Check d43S2 [18,520,288,192]=true :=
  d43CheckFast_eq d43S2 [18,520,288,192] ▸ (by decide +kernel : d43CheckFast d43S2 [18,520,288,192]=true)
theorem d43CaseBudget_2_17 :
    d43CaseBudgetFast d43S2 [130,40,80,768]=0 := by decide +kernel
theorem d43Check_2_17 : d43Check d43S2 [130,40,80,768]=true :=
  d43CheckFast_eq d43S2 [130,40,80,768] ▸ (by decide +kernel : d43CheckFast d43S2 [130,40,80,768]=true)
theorem d43CaseBudget_2_18 :
    d43CaseBudgetFast d43S2 [130,40,528,320]=0 := by decide +kernel
theorem d43Check_2_18 : d43Check d43S2 [130,40,528,320]=true :=
  d43CheckFast_eq d43S2 [130,40,528,320] ▸ (by decide +kernel : d43CheckFast d43S2 [130,40,528,320]=true)
theorem d43CaseBudget_2_19 :
    d43CaseBudgetFast d43S2 [130,72,48,768]=0 := by decide +kernel
theorem d43Check_2_19 : d43Check d43S2 [130,72,48,768]=true :=
  d43CheckFast_eq d43S2 [130,72,48,768] ▸ (by decide +kernel : d43CheckFast d43S2 [130,72,48,768]=true)
theorem d43CaseBudget_2_20 :
    d43CaseBudgetFast d43S2 [130,72,528,288]=0 := by decide +kernel
theorem d43Check_2_20 : d43Check d43S2 [130,72,528,288]=true :=
  d43CheckFast_eq d43S2 [130,72,528,288] ▸ (by decide +kernel : d43CheckFast d43S2 [130,72,528,288]=true)
theorem d43CaseBudget_2_21 :
    d43CaseBudgetFast d43S2 [130,264,80,544]=0 := by decide +kernel
theorem d43Check_2_21 : d43Check d43S2 [130,264,80,544]=true :=
  d43CheckFast_eq d43S2 [130,264,80,544] ▸ (by decide +kernel : d43CheckFast d43S2 [130,264,80,544]=true)
theorem d43CaseBudget_2_22 :
    d43CaseBudgetFast d43S2 [130,520,80,288]=0 := by decide +kernel
theorem d43Check_2_22 : d43Check d43S2 [130,520,80,288]=true :=
  d43CheckFast_eq d43S2 [130,520,80,288] ▸ (by decide +kernel : d43CheckFast d43S2 [130,520,80,288]=true)
theorem d43CaseBudget_2_23 :
    d43CaseBudgetFast d43S2 [258,40,80,640]=27 := by decide +kernel
theorem d43Check_2_23 : d43Check d43S2 [258,40,80,640]=true :=
  d43CheckFast_eq d43S2 [258,40,80,640] ▸ (by decide +kernel : d43CheckFast d43S2 [258,40,80,640]=true)
end B51ThreeCommon
