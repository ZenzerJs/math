import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_32 :
    d17CaseBudgetFast d17S3 [66,520,48,384]=0 := by decide +kernel
theorem d17Check_3_32 : d17Check d17S3 [66,520,48,384]=true :=
  d17CheckFast_eq d17S3 [66,520,48,384] ▸ (by decide +kernel : d17CheckFast d17S3 [66,520,48,384]=true)
theorem d17CaseBudget_3_33 :
    d17CaseBudgetFast d17S3 [66,520,144,288]=48 := by decide +kernel
theorem d17Check_3_33 : d17Check d17S3 [66,520,144,288]=true :=
  d17CheckFast_eq d17S3 [66,520,144,288] ▸ (by decide +kernel : d17CheckFast d17S3 [66,520,144,288]=true)
theorem d17CaseBudget_3_34 :
    d17CaseBudgetFast d17S3 [130,40,80,768]=12 := by decide +kernel
theorem d17Check_3_34 : d17Check d17S3 [130,40,80,768]=true :=
  d17CheckFast_eq d17S3 [130,40,80,768] ▸ (by decide +kernel : d17CheckFast d17S3 [130,40,80,768]=true)
theorem d17CaseBudget_3_35 :
    d17CaseBudgetFast d17S3 [130,40,528,320]=0 := by decide +kernel
theorem d17Check_3_35 : d17Check d17S3 [130,40,528,320]=true :=
  d17CheckFast_eq d17S3 [130,40,528,320] ▸ (by decide +kernel : d17CheckFast d17S3 [130,40,528,320]=true)
theorem d17CaseBudget_3_36 :
    d17CaseBudgetFast d17S3 [130,72,48,768]=0 := by decide +kernel
theorem d17Check_3_36 : d17Check d17S3 [130,72,48,768]=true :=
  d17CheckFast_eq d17S3 [130,72,48,768] ▸ (by decide +kernel : d17CheckFast d17S3 [130,72,48,768]=true)
theorem d17CaseBudget_3_37 :
    d17CaseBudgetFast d17S3 [130,72,528,288]=0 := by decide +kernel
theorem d17Check_3_37 : d17Check d17S3 [130,72,528,288]=true :=
  d17CheckFast_eq d17S3 [130,72,528,288] ▸ (by decide +kernel : d17CheckFast d17S3 [130,72,528,288]=true)
theorem d17CaseBudget_3_38 :
    d17CaseBudgetFast d17S3 [130,264,80,544]=0 := by decide +kernel
theorem d17Check_3_38 : d17Check d17S3 [130,264,80,544]=true :=
  d17CheckFast_eq d17S3 [130,264,80,544] ▸ (by decide +kernel : d17CheckFast d17S3 [130,264,80,544]=true)
theorem d17CaseBudget_3_39 :
    d17CaseBudgetFast d17S3 [130,520,48,320]=0 := by decide +kernel
theorem d17Check_3_39 : d17Check d17S3 [130,520,48,320]=true :=
  d17CheckFast_eq d17S3 [130,520,48,320] ▸ (by decide +kernel : d17CheckFast d17S3 [130,520,48,320]=true)
end B51ThreeCommon
