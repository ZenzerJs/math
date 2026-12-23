import B51ThreeCommon5443D43580Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d43CaseBudget_2_8 :
    d43CaseBudgetFast d43S2 [18,40,192,768]=120 := by decide +kernel
theorem d43Check_2_8 : d43Check d43S2 [18,40,192,768]=true :=
  d43CheckFast_eq d43S2 [18,40,192,768] ▸ (by decide +kernel : d43CheckFast d43S2 [18,40,192,768]=true)
theorem d43CaseBudget_2_9 :
    d43CaseBudgetFast d43S2 [18,40,320,640]=6 := by decide +kernel
theorem d43Check_2_9 : d43Check d43S2 [18,40,320,640]=true :=
  d43CheckFast_eq d43S2 [18,40,320,640] ▸ (by decide +kernel : d43CheckFast d43S2 [18,40,320,640]=true)
theorem d43CaseBudget_2_10 :
    d43CaseBudgetFast d43S2 [18,72,160,768]=52 := by decide +kernel
theorem d43Check_2_10 : d43Check d43S2 [18,72,160,768]=true :=
  d43CheckFast_eq d43S2 [18,72,160,768] ▸ (by decide +kernel : d43CheckFast d43S2 [18,72,160,768]=true)
theorem d43CaseBudget_2_11 :
    d43CaseBudgetFast d43S2 [18,72,288,640]=0 := by decide +kernel
theorem d43Check_2_11 : d43Check d43S2 [18,72,288,640]=true :=
  d43CheckFast_eq d43S2 [18,72,288,640] ▸ (by decide +kernel : d43CheckFast d43S2 [18,72,288,640]=true)
theorem d43CaseBudget_2_12 :
    d43CaseBudgetFast d43S2 [18,72,544,384]=15 := by decide +kernel
theorem d43Check_2_12 : d43Check d43S2 [18,72,544,384]=true :=
  d43CheckFast_eq d43S2 [18,72,544,384] ▸ (by decide +kernel : d43CheckFast d43S2 [18,72,544,384]=true)
theorem d43CaseBudget_2_13 :
    d43CaseBudgetFast d43S2 [18,136,544,320]=24 := by decide +kernel
theorem d43Check_2_13 : d43Check d43S2 [18,136,544,320]=true :=
  d43CheckFast_eq d43S2 [18,136,544,320] ▸ (by decide +kernel : d43CheckFast d43S2 [18,136,544,320]=true)
theorem d43CaseBudget_2_14 :
    d43CaseBudgetFast d43S2 [18,264,544,192]=36 := by decide +kernel
theorem d43Check_2_14 : d43Check d43S2 [18,264,544,192]=true :=
  d43CheckFast_eq d43S2 [18,264,544,192] ▸ (by decide +kernel : d43CheckFast d43S2 [18,264,544,192]=true)
theorem d43CaseBudget_2_15 :
    d43CaseBudgetFast d43S2 [18,520,160,320]=51 := by decide +kernel
theorem d43Check_2_15 : d43Check d43S2 [18,520,160,320]=true :=
  d43CheckFast_eq d43S2 [18,520,160,320] ▸ (by decide +kernel : d43CheckFast d43S2 [18,520,160,320]=true)
end B51ThreeCommon
