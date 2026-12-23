import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_48 :
    d17CaseBudgetFast d17S3 [258,520,80,160]=189 := by decide +kernel
theorem d17Check_3_48 : d17Check d17S3 [258,520,80,160]=true :=
  d17CheckFast_eq d17S3 [258,520,80,160] ▸ (by decide +kernel : d17CheckFast d17S3 [258,520,80,160]=true)
theorem d17CaseBudget_3_49 :
    d17CaseBudgetFast d17S3 [514,40,80,384]=45 := by decide +kernel
theorem d17Check_3_49 : d17Check d17S3 [514,40,80,384]=true :=
  d17CheckFast_eq d17S3 [514,40,80,384] ▸ (by decide +kernel : d17CheckFast d17S3 [514,40,80,384]=true)
theorem d17CaseBudget_3_50 :
    d17CaseBudgetFast d17S3 [514,40,144,320]=105 := by decide +kernel
theorem d17Check_3_50 : d17Check d17S3 [514,40,144,320]=true :=
  d17CheckFast_eq d17S3 [514,40,144,320] ▸ (by decide +kernel : d17CheckFast d17S3 [514,40,144,320]=true)
theorem d17CaseBudget_3_51 :
    d17CaseBudgetFast d17S3 [514,72,48,384]=0 := by decide +kernel
theorem d17Check_3_51 : d17Check d17S3 [514,72,48,384]=true :=
  d17CheckFast_eq d17S3 [514,72,48,384] ▸ (by decide +kernel : d17CheckFast d17S3 [514,72,48,384]=true)
theorem d17CaseBudget_3_52 :
    d17CaseBudgetFast d17S3 [514,72,144,288]=48 := by decide +kernel
theorem d17Check_3_52 : d17Check d17S3 [514,72,144,288]=true :=
  d17CheckFast_eq d17S3 [514,72,144,288] ▸ (by decide +kernel : d17CheckFast d17S3 [514,72,144,288]=true)
theorem d17CaseBudget_3_53 :
    d17CaseBudgetFast d17S3 [514,136,48,320]=300 := by decide +kernel
theorem d17Check_3_53 : d17Check d17S3 [514,136,48,320]=true :=
  d17CheckFast_eq d17S3 [514,136,48,320] ▸ (by decide +kernel : d17CheckFast d17S3 [514,136,48,320]=true)
theorem d17CaseBudget_3_54 :
    d17CaseBudgetFast d17S3 [514,136,80,288]=189 := by decide +kernel
theorem d17Check_3_54 : d17Check d17S3 [514,136,80,288]=true :=
  d17CheckFast_eq d17S3 [514,136,80,288] ▸ (by decide +kernel : d17CheckFast d17S3 [514,136,80,288]=true)
theorem d17CaseBudget_3_55 :
    d17CaseBudgetFast d17S3 [514,264,48,192]=12 := by decide +kernel
theorem d17Check_3_55 : d17Check d17S3 [514,264,48,192]=true :=
  d17CheckFast_eq d17S3 [514,264,48,192] ▸ (by decide +kernel : d17CheckFast d17S3 [514,264,48,192]=true)
end B51ThreeCommon
