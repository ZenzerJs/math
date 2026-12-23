import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_1_16 :
    d46CaseBudgetFast d46S1 [34,516,72,384]=2 := by decide +kernel
theorem d46Check_1_16 : d46Check d46S1 [34,516,72,384]=true :=
  d46CheckFast_eq d46S1 [34,516,72,384] ▸ (by decide +kernel : d46CheckFast d46S1 [34,516,72,384]=true)
theorem d46CaseBudget_1_17 :
    d46CaseBudgetFast d46S1 [34,516,136,320]=102 := by decide +kernel
theorem d46Check_1_17 : d46Check d46S1 [34,516,136,320]=true :=
  d46CheckFast_eq d46S1 [34,516,136,320] ▸ (by decide +kernel : d46CheckFast d46S1 [34,516,136,320]=true)
theorem d46CaseBudget_1_18 :
    d46CaseBudgetFast d46S1 [34,516,264,192]=1 := by decide +kernel
theorem d46Check_1_18 : d46Check d46S1 [34,516,264,192]=true :=
  d46CheckFast_eq d46S1 [34,516,264,192] ▸ (by decide +kernel : d46CheckFast d46S1 [34,516,264,192]=true)
theorem d46CaseBudget_1_19 :
    d46CaseBudgetFast d46S1 [66,132,40,768]=70 := by decide +kernel
theorem d46Check_1_19 : d46Check d46S1 [66,132,40,768]=true :=
  d46CheckFast_eq d46S1 [66,132,40,768] ▸ (by decide +kernel : d46CheckFast d46S1 [66,132,40,768]=true)
theorem d46CaseBudget_1_20 :
    d46CaseBudgetFast d46S1 [66,132,264,544]=24 := by decide +kernel
theorem d46Check_1_20 : d46Check d46S1 [66,132,264,544]=true :=
  d46CheckFast_eq d46S1 [66,132,264,544] ▸ (by decide +kernel : d46CheckFast d46S1 [66,132,264,544]=true)
theorem d46CaseBudget_1_21 :
    d46CaseBudgetFast d46S1 [66,132,520,288]=16 := by decide +kernel
theorem d46Check_1_21 : d46Check d46S1 [66,132,520,288]=true :=
  d46CheckFast_eq d46S1 [66,132,520,288] ▸ (by decide +kernel : d46CheckFast d46S1 [66,132,520,288]=true)
theorem d46CaseBudget_1_22 :
    d46CaseBudgetFast d46S1 [66,260,40,640]=70 := by decide +kernel
theorem d46Check_1_22 : d46Check d46S1 [66,260,40,640]=true :=
  d46CheckFast_eq d46S1 [66,260,40,640] ▸ (by decide +kernel : d46CheckFast d46S1 [66,260,40,640]=true)
theorem d46CaseBudget_1_23 :
    d46CaseBudgetFast d46S1 [66,260,136,544]=64 := by decide +kernel
theorem d46Check_1_23 : d46Check d46S1 [66,260,136,544]=true :=
  d46CheckFast_eq d46S1 [66,260,136,544] ▸ (by decide +kernel : d46CheckFast d46S1 [66,260,136,544]=true)
end B51ThreeCommon
