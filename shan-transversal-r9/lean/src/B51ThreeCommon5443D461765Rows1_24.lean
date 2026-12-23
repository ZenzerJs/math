import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_1_24 :
    d46CaseBudgetFast d46S1 [66,260,520,160]=225 := by decide +kernel
theorem d46Check_1_24 : d46Check d46S1 [66,260,520,160]=true :=
  d46CheckFast_eq d46S1 [66,260,520,160] ▸ (by decide +kernel : d46CheckFast d46S1 [66,260,520,160]=true)
theorem d46CaseBudget_1_25 :
    d46CaseBudgetFast d46S1 [66,516,40,384]=70 := by decide +kernel
theorem d46Check_1_25 : d46Check d46S1 [66,516,40,384]=true :=
  d46CheckFast_eq d46S1 [66,516,40,384] ▸ (by decide +kernel : d46CheckFast d46S1 [66,516,40,384]=true)
theorem d46CaseBudget_1_26 :
    d46CaseBudgetFast d46S1 [66,516,136,288]=231 := by decide +kernel
theorem d46Check_1_26 : d46Check d46S1 [66,516,136,288]=true :=
  d46CheckFast_eq d46S1 [66,516,136,288] ▸ (by decide +kernel : d46CheckFast d46S1 [66,516,136,288]=true)
theorem d46CaseBudget_1_27 :
    d46CaseBudgetFast d46S1 [66,516,264,160]=50 := by decide +kernel
theorem d46Check_1_27 : d46Check d46S1 [66,516,264,160]=true :=
  d46CheckFast_eq d46S1 [66,516,264,160] ▸ (by decide +kernel : d46CheckFast d46S1 [66,516,264,160]=true)
theorem d46CaseBudget_1_28 :
    d46CaseBudgetFast d46S1 [130,260,72,544]=55 := by decide +kernel
theorem d46Check_1_28 : d46Check d46S1 [130,260,72,544]=true :=
  d46CheckFast_eq d46S1 [130,260,72,544] ▸ (by decide +kernel : d46CheckFast d46S1 [130,260,72,544]=true)
theorem d46CaseBudget_1_29 :
    d46CaseBudgetFast d46S1 [130,516,40,320]=40 := by decide +kernel
theorem d46Check_1_29 : d46Check d46S1 [130,516,40,320]=true :=
  d46CheckFast_eq d46S1 [130,516,40,320] ▸ (by decide +kernel : d46CheckFast d46S1 [130,516,40,320]=true)
theorem d46CaseBudget_1_30 :
    d46CaseBudgetFast d46S1 [130,516,72,288]=5 := by decide +kernel
theorem d46Check_1_30 : d46Check d46S1 [130,516,72,288]=true :=
  d46CheckFast_eq d46S1 [130,516,72,288] ▸ (by decide +kernel : d46CheckFast d46S1 [130,516,72,288]=true)
theorem d46CaseBudget_1_31 :
    d46CaseBudgetFast d46S1 [258,516,40,192]=0 := by decide +kernel
theorem d46Check_1_31 : d46Check d46S1 [258,516,40,192]=true :=
  d46CheckFast_eq d46S1 [258,516,40,192] ▸ (by decide +kernel : d46CheckFast d46S1 [258,516,40,192]=true)
end B51ThreeCommon
