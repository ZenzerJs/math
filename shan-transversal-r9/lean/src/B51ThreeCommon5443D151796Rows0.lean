import B51ThreeCommon5443D151796Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d15Check_0_0 : d15Check d15S0 [10,36,320,640]=true :=
  d15CheckFast_eq d15S0 [10,36,320,640] ▸ (by decide +kernel : d15CheckFast d15S0 [10,36,320,640]=true)
theorem d15Check_0_1 : d15Check d15S0 [10,68,288,640]=true :=
  d15CheckFast_eq d15S0 [10,68,288,640] ▸ (by decide +kernel : d15CheckFast d15S0 [10,68,288,640]=true)
theorem d15Check_0_2 : d15Check d15S0 [10,132,288,576]=true :=
  d15CheckFast_eq d15S0 [10,132,288,576] ▸ (by decide +kernel : d15CheckFast d15S0 [10,132,288,576]=true)
theorem d15Check_0_3 : d15Check d15S0 [10,260,160,576]=true :=
  d15CheckFast_eq d15S0 [10,260,160,576] ▸ (by decide +kernel : d15CheckFast d15S0 [10,260,160,576]=true)
theorem d15Check_0_4 : d15Check d15S0 [34,68,264,640]=true :=
  d15CheckFast_eq d15S0 [34,68,264,640] ▸ (by decide +kernel : d15CheckFast d15S0 [34,68,264,640]=true)
theorem d15Check_0_5 : d15Check d15S0 [34,132,264,576]=true :=
  d15CheckFast_eq d15S0 [34,132,264,576] ▸ (by decide +kernel : d15CheckFast d15S0 [34,132,264,576]=true)
theorem d15Check_0_6 : d15Check d15S0 [34,260,72,640]=true :=
  d15CheckFast_eq d15S0 [34,260,72,640] ▸ (by decide +kernel : d15CheckFast d15S0 [34,260,72,640]=true)
theorem d15Check_0_7 : d15Check d15S0 [34,260,136,576]=true :=
  d15CheckFast_eq d15S0 [34,260,136,576] ▸ (by decide +kernel : d15CheckFast d15S0 [34,260,136,576]=true)
theorem d15Check_0_8 : d15Check d15S0 [66,132,264,544]=true :=
  d15CheckFast_eq d15S0 [66,132,264,544] ▸ (by decide +kernel : d15CheckFast d15S0 [66,132,264,544]=true)
theorem d15Check_0_9 : d15Check d15S0 [66,260,40,640]=true :=
  d15CheckFast_eq d15S0 [66,260,40,640] ▸ (by decide +kernel : d15CheckFast d15S0 [66,260,40,640]=true)
theorem d15Check_0_10 : d15Check d15S0 [66,260,136,544]=true :=
  d15CheckFast_eq d15S0 [66,260,136,544] ▸ (by decide +kernel : d15CheckFast d15S0 [66,260,136,544]=true)
theorem d15Check_0_11 : d15Check d15S0 [66,260,520,160]=true :=
  d15CheckFast_eq d15S0 [66,260,520,160] ▸ (by decide +kernel : d15CheckFast d15S0 [66,260,520,160]=true)
theorem d15Check_0_12 : d15Check d15S0 [130,260,40,576]=true :=
  d15CheckFast_eq d15S0 [130,260,40,576] ▸ (by decide +kernel : d15CheckFast d15S0 [130,260,40,576]=true)
theorem d15Check_0_13 : d15Check d15S0 [130,260,72,544]=true :=
  d15CheckFast_eq d15S0 [130,260,72,544] ▸ (by decide +kernel : d15CheckFast d15S0 [130,260,72,544]=true)
theorem d15Check_0_14 : d15Check d15S0 [258,516,72,160]=true :=
  d15CheckFast_eq d15S0 [258,516,72,160] ▸ (by decide +kernel : d15CheckFast d15S0 [258,516,72,160]=true)
theorem d15Checked0 : (d15N1Rep d15S0).all (d15Check d15S0)=true := by
  change ([[10,36,320,640],[10,68,288,640],[10,132,288,576],[10,260,160,576],[34,68,264,640],[34,132,264,576],[34,260,72,640],[34,260,136,576],[66,132,264,544],[66,260,40,640],[66,260,136,544],[66,260,520,160],[130,260,40,576],[130,260,72,544],[258,516,72,160]] : List (List Nat)).all (d15Check d15S0)=true
  simp only [List.all_cons,List.all_nil,d15Check_0_0,d15Check_0_1,d15Check_0_2,d15Check_0_3,d15Check_0_4,d15Check_0_5,d15Check_0_6,d15Check_0_7,d15Check_0_8,d15Check_0_9,d15Check_0_10,d15Check_0_11,d15Check_0_12,d15Check_0_13,d15Check_0_14,Bool.and_self]
end B51ThreeCommon
