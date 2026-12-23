import B51ThreeCommon5443D151796Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d15Check_1_0 : d15Check d15S1 [10,36,192,768]=true :=
  d15CheckFast_eq d15S1 [10,36,192,768] ▸ (by decide +kernel : d15CheckFast d15S1 [10,36,192,768]=true)
theorem d15Check_1_1 : d15Check d15S1 [10,36,320,640]=true :=
  d15CheckFast_eq d15S1 [10,36,320,640] ▸ (by decide +kernel : d15CheckFast d15S1 [10,36,320,640]=true)
theorem d15Check_1_2 : d15Check d15S1 [10,132,544,320]=true :=
  d15CheckFast_eq d15S1 [10,132,544,320] ▸ (by decide +kernel : d15CheckFast d15S1 [10,132,544,320]=true)
theorem d15Check_1_3 : d15Check d15S1 [10,260,544,192]=true :=
  d15CheckFast_eq d15S1 [10,260,544,192] ▸ (by decide +kernel : d15CheckFast d15S1 [10,260,544,192]=true)
theorem d15Check_1_4 : d15Check d15S1 [34,68,136,768]=true :=
  d15CheckFast_eq d15S1 [34,68,136,768] ▸ (by decide +kernel : d15CheckFast d15S1 [34,68,136,768]=true)
theorem d15Check_1_5 : d15Check d15S1 [34,68,264,640]=true :=
  d15CheckFast_eq d15S1 [34,68,264,640] ▸ (by decide +kernel : d15CheckFast d15S1 [34,68,264,640]=true)
theorem d15Check_1_6 : d15Check d15S1 [34,132,72,768]=true :=
  d15CheckFast_eq d15S1 [34,132,72,768] ▸ (by decide +kernel : d15CheckFast d15S1 [34,132,72,768]=true)
theorem d15Check_1_7 : d15Check d15S1 [34,132,520,320]=true :=
  d15CheckFast_eq d15S1 [34,132,520,320] ▸ (by decide +kernel : d15CheckFast d15S1 [34,132,520,320]=true)
theorem d15Check_1_8 : d15Check d15S1 [34,260,72,640]=true :=
  d15CheckFast_eq d15S1 [34,260,72,640] ▸ (by decide +kernel : d15CheckFast d15S1 [34,260,72,640]=true)
theorem d15Check_1_9 : d15Check d15S1 [34,260,520,192]=true :=
  d15CheckFast_eq d15S1 [34,260,520,192] ▸ (by decide +kernel : d15CheckFast d15S1 [34,260,520,192]=true)
theorem d15Check_1_10 : d15Check d15S1 [34,516,72,384]=true :=
  d15CheckFast_eq d15S1 [34,516,72,384] ▸ (by decide +kernel : d15CheckFast d15S1 [34,516,72,384]=true)
theorem d15Check_1_11 : d15Check d15S1 [34,516,136,320]=true :=
  d15CheckFast_eq d15S1 [34,516,136,320] ▸ (by decide +kernel : d15CheckFast d15S1 [34,516,136,320]=true)
theorem d15Check_1_12 : d15Check d15S1 [34,516,264,192]=true :=
  d15CheckFast_eq d15S1 [34,516,264,192] ▸ (by decide +kernel : d15CheckFast d15S1 [34,516,264,192]=true)
theorem d15Check_1_13 : d15Check d15S1 [130,260,72,544]=true :=
  d15CheckFast_eq d15S1 [130,260,72,544] ▸ (by decide +kernel : d15CheckFast d15S1 [130,260,72,544]=true)
theorem d15Check_1_14 : d15Check d15S1 [258,516,40,192]=true :=
  d15CheckFast_eq d15S1 [258,516,40,192] ▸ (by decide +kernel : d15CheckFast d15S1 [258,516,40,192]=true)
theorem d15Checked1 : (d15N1Rep d15S1).all (d15Check d15S1)=true := by
  change ([[10,36,192,768],[10,36,320,640],[10,132,544,320],[10,260,544,192],[34,68,136,768],[34,68,264,640],[34,132,72,768],[34,132,520,320],[34,260,72,640],[34,260,520,192],[34,516,72,384],[34,516,136,320],[34,516,264,192],[130,260,72,544],[258,516,40,192]] : List (List Nat)).all (d15Check d15S1)=true
  simp only [List.all_cons,List.all_nil,d15Check_1_0,d15Check_1_1,d15Check_1_2,d15Check_1_3,d15Check_1_4,d15Check_1_5,d15Check_1_6,d15Check_1_7,d15Check_1_8,d15Check_1_9,d15Check_1_10,d15Check_1_11,d15Check_1_12,d15Check_1_13,d15Check_1_14,Bool.and_self]
end B51ThreeCommon
