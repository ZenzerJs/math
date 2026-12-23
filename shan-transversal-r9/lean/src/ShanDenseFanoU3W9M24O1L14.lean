import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_14 : CutState := ⟨18,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],7,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_14_exact :
    (ownerCutU3W9 24 1 2)[14]? = some state_snap24_1_14 := by decide +kernel

set_option maxHeartbeats 0 in
theorem snap24_1_14_children :
    frontier 4 2 state_snap24_1_14 = [] := by decide +kernel

theorem cut_u3_24_1_14 : cutAt 4 (ownerCutU3W9 24 1 2) 14 = false := by
  unfold cutAt
  rw [snap24_1_14_exact]
  change cutEval 4 state_snap24_1_14 = false
  rw [← frontier_correct 4 2, snap24_1_14_children]
  rfl
#print axioms cut_u3_24_1_14
end ShanDenseSearch
