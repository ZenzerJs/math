import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_24 :
    d17CaseBudgetFast d17S3 [34,520,144,320]=0 := by decide +kernel
theorem d17Check_3_24 : d17Check d17S3 [34,520,144,320]=true :=
  d17CheckFast_eq d17S3 [34,520,144,320] ▸ (by decide +kernel : d17CheckFast d17S3 [34,520,144,320]=true)
theorem d17CaseBudget_3_25 :
    d17CaseBudgetFast d17S3 [66,40,144,768]=120 := by decide +kernel
theorem d17Check_3_25 : d17Check d17S3 [66,40,144,768]=true :=
  d17CheckFast_eq d17S3 [66,40,144,768] ▸ (by decide +kernel : d17CheckFast d17S3 [66,40,144,768]=true)
theorem d17CaseBudget_3_26 :
    d17CaseBudgetFast d17S3 [66,40,528,384]=12 := by decide +kernel
theorem d17Check_3_26 : d17Check d17S3 [66,40,528,384]=true :=
  d17CheckFast_eq d17S3 [66,40,528,384] ▸ (by decide +kernel : d17CheckFast d17S3 [66,40,528,384]=true)
theorem d17CaseBudget_3_27 :
    d17CaseBudgetFast d17S3 [66,136,48,768]=65 := by decide +kernel
theorem d17Check_3_27 : d17Check d17S3 [66,136,48,768]=true :=
  d17CheckFast_eq d17S3 [66,136,48,768] ▸ (by decide +kernel : d17CheckFast d17S3 [66,136,48,768]=true)
theorem d17CaseBudget_3_28 :
    d17CaseBudgetFast d17S3 [66,136,528,288]=68 := by decide +kernel
theorem d17Check_3_28 : d17Check d17S3 [66,136,528,288]=true :=
  d17CheckFast_eq d17S3 [66,136,528,288] ▸ (by decide +kernel : d17CheckFast d17S3 [66,136,528,288]=true)
theorem d17CaseBudget_3_29 :
    d17CaseBudgetFast d17S3 [66,264,48,640]=15 := by decide +kernel
theorem d17Check_3_29 : d17Check d17S3 [66,264,48,640]=true :=
  d17CheckFast_eq d17S3 [66,264,48,640] ▸ (by decide +kernel : d17CheckFast d17S3 [66,264,48,640]=true)
theorem d17CaseBudget_3_30 :
    d17CaseBudgetFast d17S3 [66,264,144,544]=6 := by decide +kernel
theorem d17Check_3_30 : d17Check d17S3 [66,264,144,544]=true :=
  d17CheckFast_eq d17S3 [66,264,144,544] ▸ (by decide +kernel : d17CheckFast d17S3 [66,264,144,544]=true)
theorem d17CaseBudget_3_31 :
    d17CaseBudgetFast d17S3 [66,264,528,160]=18 := by decide +kernel
theorem d17Check_3_31 : d17Check d17S3 [66,264,528,160]=true :=
  d17CheckFast_eq d17S3 [66,264,528,160] ▸ (by decide +kernel : d17CheckFast d17S3 [66,264,528,160]=true)
end B51ThreeCommon
