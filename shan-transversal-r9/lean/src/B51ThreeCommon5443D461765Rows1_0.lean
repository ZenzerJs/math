import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_1_0 :
    d46CaseBudgetFast d46S1 [10,36,192,768]=90 := by decide +kernel
theorem d46Check_1_0 : d46Check d46S1 [10,36,192,768]=true :=
  d46CheckFast_eq d46S1 [10,36,192,768] ▸ (by decide +kernel : d46CheckFast d46S1 [10,36,192,768]=true)
theorem d46CaseBudget_1_1 :
    d46CaseBudgetFast d46S1 [10,36,320,640]=128 := by decide +kernel
theorem d46Check_1_1 : d46Check d46S1 [10,36,320,640]=true :=
  d46CheckFast_eq d46S1 [10,36,320,640] ▸ (by decide +kernel : d46CheckFast d46S1 [10,36,320,640]=true)
theorem d46CaseBudget_1_2 :
    d46CaseBudgetFast d46S1 [10,68,160,768]=147 := by decide +kernel
theorem d46Check_1_2 : d46Check d46S1 [10,68,160,768]=true :=
  d46CheckFast_eq d46S1 [10,68,160,768] ▸ (by decide +kernel : d46CheckFast d46S1 [10,68,160,768]=true)
theorem d46CaseBudget_1_3 :
    d46CaseBudgetFast d46S1 [10,68,288,640]=30 := by decide +kernel
theorem d46Check_1_3 : d46Check d46S1 [10,68,288,640]=true :=
  d46CheckFast_eq d46S1 [10,68,288,640] ▸ (by decide +kernel : d46CheckFast d46S1 [10,68,288,640]=true)
theorem d46CaseBudget_1_4 :
    d46CaseBudgetFast d46S1 [10,68,544,384]=64 := by decide +kernel
theorem d46Check_1_4 : d46Check d46S1 [10,68,544,384]=true :=
  d46CheckFast_eq d46S1 [10,68,544,384] ▸ (by decide +kernel : d46CheckFast d46S1 [10,68,544,384]=true)
theorem d46CaseBudget_1_5 :
    d46CaseBudgetFast d46S1 [10,132,544,320]=60 := by decide +kernel
theorem d46Check_1_5 : d46Check d46S1 [10,132,544,320]=true :=
  d46CheckFast_eq d46S1 [10,132,544,320] ▸ (by decide +kernel : d46CheckFast d46S1 [10,132,544,320]=true)
theorem d46CaseBudget_1_6 :
    d46CaseBudgetFast d46S1 [10,260,544,192]=9 := by decide +kernel
theorem d46Check_1_6 : d46Check d46S1 [10,260,544,192]=true :=
  d46CheckFast_eq d46S1 [10,260,544,192] ▸ (by decide +kernel : d46CheckFast d46S1 [10,260,544,192]=true)
theorem d46CaseBudget_1_7 :
    d46CaseBudgetFast d46S1 [10,516,160,320]=72 := by decide +kernel
theorem d46Check_1_7 : d46Check d46S1 [10,516,160,320]=true :=
  d46CheckFast_eq d46S1 [10,516,160,320] ▸ (by decide +kernel : d46CheckFast d46S1 [10,516,160,320]=true)
end B51ThreeCommon
