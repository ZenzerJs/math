import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_2_0 :
    d43CaseBudgetFast d43S2 [10,48,192,768]=40 := by decide +kernel
theorem d43Check_2_0 : d43Check d43S2 [10,48,192,768]=true :=
  d43CheckFast_eq d43S2 [10,48,192,768] ▸ (by decide +kernel : d43CheckFast d43S2 [10,48,192,768]=true)
theorem d43CaseBudget_2_1 :
    d43CaseBudgetFast d43S2 [10,48,320,640]=16 := by decide +kernel
theorem d43Check_2_1 : d43Check d43S2 [10,48,320,640]=true :=
  d43CheckFast_eq d43S2 [10,48,320,640] ▸ (by decide +kernel : d43CheckFast d43S2 [10,48,320,640]=true)
theorem d43CaseBudget_2_2 :
    d43CaseBudgetFast d43S2 [10,80,160,768]=32 := by decide +kernel
theorem d43Check_2_2 : d43Check d43S2 [10,80,160,768]=true :=
  d43CheckFast_eq d43S2 [10,80,160,768] ▸ (by decide +kernel : d43CheckFast d43S2 [10,80,160,768]=true)
theorem d43CaseBudget_2_3 :
    d43CaseBudgetFast d43S2 [10,80,288,640]=20 := by decide +kernel
theorem d43Check_2_3 : d43Check d43S2 [10,80,288,640]=true :=
  d43CheckFast_eq d43S2 [10,80,288,640] ▸ (by decide +kernel : d43CheckFast d43S2 [10,80,288,640]=true)
theorem d43CaseBudget_2_4 :
    d43CaseBudgetFast d43S2 [10,80,544,384]=9 := by decide +kernel
theorem d43Check_2_4 : d43Check d43S2 [10,80,544,384]=true :=
  d43CheckFast_eq d43S2 [10,80,544,384] ▸ (by decide +kernel : d43CheckFast d43S2 [10,80,544,384]=true)
theorem d43CaseBudget_2_5 :
    d43CaseBudgetFast d43S2 [10,144,544,320]=3 := by decide +kernel
theorem d43Check_2_5 : d43Check d43S2 [10,144,544,320]=true :=
  d43CheckFast_eq d43S2 [10,144,544,320] ▸ (by decide +kernel : d43CheckFast d43S2 [10,144,544,320]=true)
theorem d43CaseBudget_2_6 :
    d43CaseBudgetFast d43S2 [10,528,160,320]=8 := by decide +kernel
theorem d43Check_2_6 : d43Check d43S2 [10,528,160,320]=true :=
  d43CheckFast_eq d43S2 [10,528,160,320] ▸ (by decide +kernel : d43CheckFast d43S2 [10,528,160,320]=true)
theorem d43CaseBudget_2_7 :
    d43CaseBudgetFast d43S2 [10,528,288,192]=5 := by decide +kernel
theorem d43Check_2_7 : d43Check d43S2 [10,528,288,192]=true :=
  d43CheckFast_eq d43S2 [10,528,288,192] ▸ (by decide +kernel : d43CheckFast d43S2 [10,528,288,192]=true)
end B51ThreeCommon
