import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_40 :
    d17CaseBudgetFast d17S3 [130,520,80,288]=16 := by decide +kernel
theorem d17Check_3_40 : d17Check d17S3 [130,520,80,288]=true :=
  d17CheckFast_eq d17S3 [130,520,80,288] ▸ (by decide +kernel : d17CheckFast d17S3 [130,520,80,288]=true)
theorem d17CaseBudget_3_41 :
    d17CaseBudgetFast d17S3 [258,40,80,640]=36 := by decide +kernel
theorem d17Check_3_41 : d17Check d17S3 [258,40,80,640]=true :=
  d17CheckFast_eq d17S3 [258,40,80,640] ▸ (by decide +kernel : d17CheckFast d17S3 [258,40,80,640]=true)
theorem d17CaseBudget_3_42 :
    d17CaseBudgetFast d17S3 [258,40,528,192]=105 := by decide +kernel
theorem d17Check_3_42 : d17Check d17S3 [258,40,528,192]=true :=
  d17CheckFast_eq d17S3 [258,40,528,192] ▸ (by decide +kernel : d17CheckFast d17S3 [258,40,528,192]=true)
theorem d17CaseBudget_3_43 :
    d17CaseBudgetFast d17S3 [258,72,48,640]=0 := by decide +kernel
theorem d17Check_3_43 : d17Check d17S3 [258,72,48,640]=true :=
  d17CheckFast_eq d17S3 [258,72,48,640] ▸ (by decide +kernel : d17CheckFast d17S3 [258,72,48,640]=true)
theorem d17CaseBudget_3_44 :
    d17CaseBudgetFast d17S3 [258,72,144,544]=0 := by decide +kernel
theorem d17Check_3_44 : d17Check d17S3 [258,72,144,544]=true :=
  d17CheckFast_eq d17S3 [258,72,144,544] ▸ (by decide +kernel : d17CheckFast d17S3 [258,72,144,544]=true)
theorem d17CaseBudget_3_45 :
    d17CaseBudgetFast d17S3 [258,72,528,160]=300 := by decide +kernel
theorem d17Check_3_45 : d17Check d17S3 [258,72,528,160]=true :=
  d17CheckFast_eq d17S3 [258,72,528,160] ▸ (by decide +kernel : d17CheckFast d17S3 [258,72,528,160]=true)
theorem d17CaseBudget_3_46 :
    d17CaseBudgetFast d17S3 [258,136,80,544]=8 := by decide +kernel
theorem d17Check_3_46 : d17Check d17S3 [258,136,80,544]=true :=
  d17CheckFast_eq d17S3 [258,136,80,544] ▸ (by decide +kernel : d17CheckFast d17S3 [258,136,80,544]=true)
theorem d17CaseBudget_3_47 :
    d17CaseBudgetFast d17S3 [258,520,48,192]=48 := by decide +kernel
theorem d17Check_3_47 : d17Check d17S3 [258,520,48,192]=true :=
  d17CheckFast_eq d17S3 [258,520,48,192] ▸ (by decide +kernel : d17CheckFast d17S3 [258,520,48,192]=true)
end B51ThreeCommon
