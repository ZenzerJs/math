import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_3_0 :
    d17CaseBudgetFast d17S3 [10,48,192,768]=20 := by decide +kernel
theorem d17Check_3_0 : d17Check d17S3 [10,48,192,768]=true :=
  d17CheckFast_eq d17S3 [10,48,192,768] ▸ (by decide +kernel : d17CheckFast d17S3 [10,48,192,768]=true)
theorem d17CaseBudget_3_1 :
    d17CaseBudgetFast d17S3 [10,48,320,640]=32 := by decide +kernel
theorem d17Check_3_1 : d17Check d17S3 [10,48,320,640]=true :=
  d17CheckFast_eq d17S3 [10,48,320,640] ▸ (by decide +kernel : d17CheckFast d17S3 [10,48,320,640]=true)
theorem d17CaseBudget_3_2 :
    d17CaseBudgetFast d17S3 [10,80,160,768]=40 := by decide +kernel
theorem d17Check_3_2 : d17Check d17S3 [10,80,160,768]=true :=
  d17CheckFast_eq d17S3 [10,80,160,768] ▸ (by decide +kernel : d17CheckFast d17S3 [10,80,160,768]=true)
theorem d17CaseBudget_3_3 :
    d17CaseBudgetFast d17S3 [10,80,288,640]=40 := by decide +kernel
theorem d17Check_3_3 : d17Check d17S3 [10,80,288,640]=true :=
  d17CheckFast_eq d17S3 [10,80,288,640] ▸ (by decide +kernel : d17CheckFast d17S3 [10,80,288,640]=true)
theorem d17CaseBudget_3_4 :
    d17CaseBudgetFast d17S3 [10,80,544,384]=6 := by decide +kernel
theorem d17Check_3_4 : d17Check d17S3 [10,80,544,384]=true :=
  d17CheckFast_eq d17S3 [10,80,544,384] ▸ (by decide +kernel : d17CheckFast d17S3 [10,80,544,384]=true)
theorem d17CaseBudget_3_5 :
    d17CaseBudgetFast d17S3 [10,144,544,320]=0 := by decide +kernel
theorem d17Check_3_5 : d17Check d17S3 [10,144,544,320]=true :=
  d17CheckFast_eq d17S3 [10,144,544,320] ▸ (by decide +kernel : d17CheckFast d17S3 [10,144,544,320]=true)
theorem d17CaseBudget_3_6 :
    d17CaseBudgetFast d17S3 [10,528,160,320]=0 := by decide +kernel
theorem d17Check_3_6 : d17Check d17S3 [10,528,160,320]=true :=
  d17CheckFast_eq d17S3 [10,528,160,320] ▸ (by decide +kernel : d17CheckFast d17S3 [10,528,160,320]=true)
theorem d17CaseBudget_3_7 :
    d17CaseBudgetFast d17S3 [10,528,288,192]=0 := by decide +kernel
theorem d17Check_3_7 : d17Check d17S3 [10,528,288,192]=true :=
  d17CheckFast_eq d17S3 [10,528,288,192] ▸ (by decide +kernel : d17CheckFast d17S3 [10,528,288,192]=true)
end B51ThreeCommon
