import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_0_8 :
    d46CaseBudgetFast d46S0 [34,260,136,576]=110 := by decide +kernel
theorem d46Check_0_8 : d46Check d46S0 [34,260,136,576]=true :=
  d46CheckFast_eq d46S0 [34,260,136,576] ▸ (by decide +kernel : d46CheckFast d46S0 [34,260,136,576]=true)
theorem d46CaseBudget_0_9 :
    d46CaseBudgetFast d46S0 [34,260,520,192]=12 := by decide +kernel
theorem d46Check_0_9 : d46Check d46S0 [34,260,520,192]=true :=
  d46CheckFast_eq d46S0 [34,260,520,192] ▸ (by decide +kernel : d46CheckFast d46S0 [34,260,520,192]=true)
theorem d46CaseBudget_0_10 :
    d46CaseBudgetFast d46S0 [66,132,264,544]=128 := by decide +kernel
theorem d46Check_0_10 : d46Check d46S0 [66,132,264,544]=true :=
  d46CheckFast_eq d46S0 [66,132,264,544] ▸ (by decide +kernel : d46CheckFast d46S0 [66,132,264,544]=true)
theorem d46CaseBudget_0_11 :
    d46CaseBudgetFast d46S0 [66,260,40,640]=48 := by decide +kernel
theorem d46Check_0_11 : d46Check d46S0 [66,260,40,640]=true :=
  d46CheckFast_eq d46S0 [66,260,40,640] ▸ (by decide +kernel : d46CheckFast d46S0 [66,260,40,640]=true)
theorem d46CaseBudget_0_12 :
    d46CaseBudgetFast d46S0 [66,260,136,544]=30 := by decide +kernel
theorem d46Check_0_12 : d46Check d46S0 [66,260,136,544]=true :=
  d46CheckFast_eq d46S0 [66,260,136,544] ▸ (by decide +kernel : d46CheckFast d46S0 [66,260,136,544]=true)
theorem d46CaseBudget_0_13 :
    d46CaseBudgetFast d46S0 [66,260,520,160]=180 := by decide +kernel
theorem d46Check_0_13 : d46Check d46S0 [66,260,520,160]=true :=
  d46CheckFast_eq d46S0 [66,260,520,160] ▸ (by decide +kernel : d46CheckFast d46S0 [66,260,520,160]=true)
theorem d46CaseBudget_0_14 :
    d46CaseBudgetFast d46S0 [130,260,40,576]=143 := by decide +kernel
theorem d46Check_0_14 : d46Check d46S0 [130,260,40,576]=true :=
  d46CheckFast_eq d46S0 [130,260,40,576] ▸ (by decide +kernel : d46CheckFast d46S0 [130,260,40,576]=true)
theorem d46CaseBudget_0_15 :
    d46CaseBudgetFast d46S0 [130,260,72,544]=25 := by decide +kernel
theorem d46Check_0_15 : d46Check d46S0 [130,260,72,544]=true :=
  d46CheckFast_eq d46S0 [130,260,72,544] ▸ (by decide +kernel : d46CheckFast d46S0 [130,260,72,544]=true)
end B51ThreeCommon
