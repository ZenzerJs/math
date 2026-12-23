import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_0_16 :
    d46CaseBudgetFast d46S0 [258,516,40,192]=308 := by decide +kernel
theorem d46Check_0_16 : d46Check d46S0 [258,516,40,192]=true :=
  d46CheckFast_eq d46S0 [258,516,40,192] ▸ (by decide +kernel : d46CheckFast d46S0 [258,516,40,192]=true)
theorem d46CaseBudget_0_17 :
    d46CaseBudgetFast d46S0 [258,516,72,160]=360 := by decide +kernel
theorem d46Check_0_17 : d46Check d46S0 [258,516,72,160]=true :=
  d46CheckFast_eq d46S0 [258,516,72,160] ▸ (by decide +kernel : d46CheckFast d46S0 [258,516,72,160]=true)
end B51ThreeCommon
