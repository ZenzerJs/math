import B51ThreeCommon5443D461765Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d46CaseBudget_1_32 :
    d46CaseBudgetFast d46S1 [258,516,72,160]=55 := by decide +kernel
theorem d46Check_1_32 : d46Check d46S1 [258,516,72,160]=true :=
  d46CheckFast_eq d46S1 [258,516,72,160] ▸ (by decide +kernel : d46CheckFast d46S1 [258,516,72,160]=true)
end B51ThreeCommon
