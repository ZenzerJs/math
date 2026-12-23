import B51ThreeCommon5443D43517Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d17CaseBudget_2_8 :
    d17CaseBudgetFast d17S2 [18,264,544,192]=3 := by decide +kernel
theorem d17Check_2_8 : d17Check d17S2 [18,264,544,192]=true :=
  d17CheckFast_eq d17S2 [18,264,544,192] ▸ (by decide +kernel : d17CheckFast d17S2 [18,264,544,192]=true)
theorem d17CaseBudget_2_9 :
    d17CaseBudgetFast d17S2 [34,72,272,640]=4 := by decide +kernel
theorem d17Check_2_9 : d17Check d17S2 [34,72,272,640]=true :=
  d17CheckFast_eq d17S2 [34,72,272,640] ▸ (by decide +kernel : d17CheckFast d17S2 [34,72,272,640]=true)
theorem d17CaseBudget_2_10 :
    d17CaseBudgetFast d17S2 [34,136,272,576]=28 := by decide +kernel
theorem d17Check_2_10 : d17Check d17S2 [34,136,272,576]=true :=
  d17CheckFast_eq d17S2 [34,136,272,576] ▸ (by decide +kernel : d17CheckFast d17S2 [34,136,272,576]=true)
theorem d17CaseBudget_2_11 :
    d17CaseBudgetFast d17S2 [34,264,144,576]=5 := by decide +kernel
theorem d17Check_2_11 : d17Check d17S2 [34,264,144,576]=true :=
  d17CheckFast_eq d17S2 [34,264,144,576] ▸ (by decide +kernel : d17CheckFast d17S2 [34,264,144,576]=true)
theorem d17CaseBudget_2_12 :
    d17CaseBudgetFast d17S2 [34,264,528,192]=8 := by decide +kernel
theorem d17Check_2_12 : d17Check d17S2 [34,264,528,192]=true :=
  d17CheckFast_eq d17S2 [34,264,528,192] ▸ (by decide +kernel : d17CheckFast d17S2 [34,264,528,192]=true)
theorem d17CaseBudget_2_13 :
    d17CaseBudgetFast d17S2 [66,40,272,640]=24 := by decide +kernel
theorem d17Check_2_13 : d17Check d17S2 [66,40,272,640]=true :=
  d17CheckFast_eq d17S2 [66,40,272,640] ▸ (by decide +kernel : d17CheckFast d17S2 [66,40,272,640]=true)
theorem d17CaseBudget_2_14 :
    d17CaseBudgetFast d17S2 [66,136,272,544]=12 := by decide +kernel
theorem d17Check_2_14 : d17Check d17S2 [66,136,272,544]=true :=
  d17CheckFast_eq d17S2 [66,136,272,544] ▸ (by decide +kernel : d17CheckFast d17S2 [66,136,272,544]=true)
theorem d17CaseBudget_2_15 :
    d17CaseBudgetFast d17S2 [66,264,48,640]=12 := by decide +kernel
theorem d17Check_2_15 : d17Check d17S2 [66,264,48,640]=true :=
  d17CheckFast_eq d17S2 [66,264,48,640] ▸ (by decide +kernel : d17CheckFast d17S2 [66,264,48,640]=true)
end B51ThreeCommon
