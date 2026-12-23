import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_8 :
    d17CaseBudgetFast d17S3 [18,40,192,768]=120 := by decide +kernel
theorem d17Check_3_8 : d17Check d17S3 [18,40,192,768]=true :=
  d17CheckFast_eq d17S3 [18,40,192,768] ▸ (by decide +kernel : d17CheckFast d17S3 [18,40,192,768]=true)
theorem d17CaseBudget_3_9 :
    d17CaseBudgetFast d17S3 [18,40,320,640]=6 := by decide +kernel
theorem d17Check_3_9 : d17Check d17S3 [18,40,320,640]=true :=
  d17CheckFast_eq d17S3 [18,40,320,640] ▸ (by decide +kernel : d17CheckFast d17S3 [18,40,320,640]=true)
theorem d17CaseBudget_3_10 :
    d17CaseBudgetFast d17S3 [18,72,160,768]=65 := by decide +kernel
theorem d17Check_3_10 : d17Check d17S3 [18,72,160,768]=true :=
  d17CheckFast_eq d17S3 [18,72,160,768] ▸ (by decide +kernel : d17CheckFast d17S3 [18,72,160,768]=true)
theorem d17CaseBudget_3_11 :
    d17CaseBudgetFast d17S3 [18,72,288,640]=0 := by decide +kernel
theorem d17Check_3_11 : d17Check d17S3 [18,72,288,640]=true :=
  d17CheckFast_eq d17S3 [18,72,288,640] ▸ (by decide +kernel : d17CheckFast d17S3 [18,72,288,640]=true)
theorem d17CaseBudget_3_12 :
    d17CaseBudgetFast d17S3 [18,72,544,384]=0 := by decide +kernel
theorem d17Check_3_12 : d17Check d17S3 [18,72,544,384]=true :=
  d17CheckFast_eq d17S3 [18,72,544,384] ▸ (by decide +kernel : d17CheckFast d17S3 [18,72,544,384]=true)
theorem d17CaseBudget_3_13 :
    d17CaseBudgetFast d17S3 [18,136,544,320]=0 := by decide +kernel
theorem d17Check_3_13 : d17Check d17S3 [18,136,544,320]=true :=
  d17CheckFast_eq d17S3 [18,136,544,320] ▸ (by decide +kernel : d17CheckFast d17S3 [18,136,544,320]=true)
theorem d17CaseBudget_3_14 :
    d17CaseBudgetFast d17S3 [18,264,544,192]=6 := by decide +kernel
theorem d17Check_3_14 : d17Check d17S3 [18,264,544,192]=true :=
  d17CheckFast_eq d17S3 [18,264,544,192] ▸ (by decide +kernel : d17CheckFast d17S3 [18,264,544,192]=true)
theorem d17CaseBudget_3_15 :
    d17CaseBudgetFast d17S3 [18,520,160,320]=68 := by decide +kernel
theorem d17Check_3_15 : d17Check d17S3 [18,520,160,320]=true :=
  d17CheckFast_eq d17S3 [18,520,160,320] ▸ (by decide +kernel : d17CheckFast d17S3 [18,520,160,320]=true)
end B51ThreeCommon
