import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap25_1_12 : CutState := ⟨20,[2564,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6152,6160]),(true,[10242,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_12_exact :
    (ownerCutU2W9 25 1 2)[12]? = some state_u2snap25_1_12 := by decide +kernel
def u2snap25_1_12C0 : CutState := ⟨19,[4609,2564,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6152,6160]),(true,[10242,10256,10272]),(false,[137,1033]),(false,[145,8209]),(false,[161,1057,8225]),(false,[]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
def u2snap25_1_12C1 : CutState := ⟨19,[4610,2564,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8736]),(true,[9217,9218,9248]),(true,[6152,6160]),(true,[10242,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[2114]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
def u2snap25_1_12C2 : CutState := ⟨19,[4616,2564,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6160]),(true,[10242,10256,10272]),(false,[137,1033]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[200,1096]),(false,[208]),(false,[1120])],4,10⟩
def u2snap25_1_12C3 : CutState := ⟨19,[2564,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6152,6160]),(true,[10242,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_12_children :
    frontier 4 1 state_u2snap25_1_12 = [u2snap25_1_12C0,u2snap25_1_12C1,u2snap25_1_12C2,u2snap25_1_12C3] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_12_child0 : cutEval 4 u2snap25_1_12C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_12_child1 : cutEval 4 u2snap25_1_12C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_12_child2 : cutEval 4 u2snap25_1_12C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_12_child3 : cutEval 4 u2snap25_1_12C3 = false := by decide +kernel
theorem cut_u2_25_1_12 : cutAt 4 (ownerCutU2W9 25 1 2) 12 = false := by
  unfold cutAt
  rw [u2snap25_1_12_exact]
  change cutEval 4 state_u2snap25_1_12 = false
  rw [← frontier_correct 4 1, u2snap25_1_12_children]
  simp [u2snap25_1_12_child0, u2snap25_1_12_child1, u2snap25_1_12_child2, u2snap25_1_12_child3]
#print axioms cut_u2_25_1_12
end ShanDenseSearch
