import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_56 :
    d17CaseBudgetFast d17S3 [514,264,80,160]=16 := by decide +kernel
theorem d17Check_3_56 : d17Check d17S3 [514,264,80,160]=true :=
  d17CheckFast_eq d17S3 [514,264,80,160] ▸ (by decide +kernel : d17CheckFast d17S3 [514,264,80,160]=true)
end B51ThreeCommon
