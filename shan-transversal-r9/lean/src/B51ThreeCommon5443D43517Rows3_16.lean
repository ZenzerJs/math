import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_16 :
    d17CaseBudgetFast d17S3 [18,520,288,192]=48 := by decide +kernel
theorem d17Check_3_16 : d17Check d17S3 [18,520,288,192]=true :=
  d17CheckFast_eq d17S3 [18,520,288,192] ▸ (by decide +kernel : d17CheckFast d17S3 [18,520,288,192]=true)
theorem d17CaseBudget_3_17 :
    d17CaseBudgetFast d17S3 [34,72,144,768]=10 := by decide +kernel
theorem d17Check_3_17 : d17Check d17S3 [34,72,144,768]=true :=
  d17CheckFast_eq d17S3 [34,72,144,768] ▸ (by decide +kernel : d17CheckFast d17S3 [34,72,144,768]=true)
theorem d17CaseBudget_3_18 :
    d17CaseBudgetFast d17S3 [34,72,528,384]=32 := by decide +kernel
theorem d17Check_3_18 : d17Check d17S3 [34,72,528,384]=true :=
  d17CheckFast_eq d17S3 [34,72,528,384] ▸ (by decide +kernel : d17CheckFast d17S3 [34,72,528,384]=true)
theorem d17CaseBudget_3_19 :
    d17CaseBudgetFast d17S3 [34,136,80,768]=32 := by decide +kernel
theorem d17Check_3_19 : d17Check d17S3 [34,136,80,768]=true :=
  d17CheckFast_eq d17S3 [34,136,80,768] ▸ (by decide +kernel : d17CheckFast d17S3 [34,136,80,768]=true)
theorem d17CaseBudget_3_20 :
    d17CaseBudgetFast d17S3 [34,136,528,320]=0 := by decide +kernel
theorem d17Check_3_20 : d17Check d17S3 [34,136,528,320]=true :=
  d17CheckFast_eq d17S3 [34,136,528,320] ▸ (by decide +kernel : d17CheckFast d17S3 [34,136,528,320]=true)
theorem d17CaseBudget_3_21 :
    d17CaseBudgetFast d17S3 [34,264,80,640]=12 := by decide +kernel
theorem d17Check_3_21 : d17Check d17S3 [34,264,80,640]=true :=
  d17CheckFast_eq d17S3 [34,264,80,640] ▸ (by decide +kernel : d17CheckFast d17S3 [34,264,80,640]=true)
theorem d17CaseBudget_3_22 :
    d17CaseBudgetFast d17S3 [34,264,528,192]=9 := by decide +kernel
theorem d17Check_3_22 : d17Check d17S3 [34,264,528,192]=true :=
  d17CheckFast_eq d17S3 [34,264,528,192] ▸ (by decide +kernel : d17CheckFast d17S3 [34,264,528,192]=true)
theorem d17CaseBudget_3_23 :
    d17CaseBudgetFast d17S3 [34,520,80,384]=40 := by decide +kernel
theorem d17Check_3_23 : d17Check d17S3 [34,520,80,384]=true :=
  d17CheckFast_eq d17S3 [34,520,80,384] ▸ (by decide +kernel : d17CheckFast d17S3 [34,520,80,384]=true)
end B51ThreeCommon
