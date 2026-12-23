import B51ThreeCommon5443D153380Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d80Check_2_16 : d80Check d80S2 [18,260,520,192]=true :=
  d80CheckFast_eq d80S2 [18,260,520,192] ▸ (by decide +kernel : d80CheckFast d80S2 [18,260,520,192]=true)
theorem d80Check_2_17 : d80Check d80S2 [18,516,72,384]=true :=
  d80CheckFast_eq d80S2 [18,516,72,384] ▸ (by decide +kernel : d80CheckFast d80S2 [18,516,72,384]=true)
theorem d80Check_2_18 : d80Check d80S2 [18,516,136,320]=true :=
  d80CheckFast_eq d80S2 [18,516,136,320] ▸ (by decide +kernel : d80CheckFast d80S2 [18,516,136,320]=true)
theorem d80Check_2_19 : d80Check d80S2 [18,516,264,192]=true :=
  d80CheckFast_eq d80S2 [18,516,264,192] ▸ (by decide +kernel : d80CheckFast d80S2 [18,516,264,192]=true)
theorem d80Check_2_20 : d80Check d80S2 [66,132,264,528]=true :=
  d80CheckFast_eq d80S2 [66,132,264,528] ▸ (by decide +kernel : d80CheckFast d80S2 [66,132,264,528]=true)
theorem d80Check_2_21 : d80Check d80S2 [66,132,520,272]=true :=
  d80CheckFast_eq d80S2 [66,132,520,272] ▸ (by decide +kernel : d80CheckFast d80S2 [66,132,520,272]=true)
theorem d80Check_2_22 : d80Check d80S2 [66,260,136,528]=true :=
  d80CheckFast_eq d80S2 [66,260,136,528] ▸ (by decide +kernel : d80CheckFast d80S2 [66,260,136,528]=true)
theorem d80Check_2_23 : d80Check d80S2 [66,516,136,272]=true :=
  d80CheckFast_eq d80S2 [66,516,136,272] ▸ (by decide +kernel : d80CheckFast d80S2 [66,516,136,272]=true)
theorem d80CaseBudget_2_16 :
    d80CaseBudgetFast d80S2 [18,260,520,192]=0 := by decide +kernel
theorem d80CaseBudget_2_17 :
    d80CaseBudgetFast d80S2 [18,516,72,384]=1 := by decide +kernel
theorem d80CaseBudget_2_18 :
    d80CaseBudgetFast d80S2 [18,516,136,320]=16 := by decide +kernel
theorem d80CaseBudget_2_19 :
    d80CaseBudgetFast d80S2 [18,516,264,192]=40 := by decide +kernel
theorem d80CaseBudget_2_20 :
    d80CaseBudgetFast d80S2 [66,132,264,528]=36 := by decide +kernel
theorem d80CaseBudget_2_21 :
    d80CaseBudgetFast d80S2 [66,132,520,272]=32 := by decide +kernel
theorem d80CaseBudget_2_22 :
    d80CaseBudgetFast d80S2 [66,260,136,528]=4 := by decide +kernel
theorem d80CaseBudget_2_23 :
    d80CaseBudgetFast d80S2 [66,516,136,272]=24 := by decide +kernel
end B51ThreeCommon
