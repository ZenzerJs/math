import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap25_1_11 : CutState := ⟨20,[2562,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6148,6152,6160]),(true,[10244,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034,4106]),(false,[146,274,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_11_exact :
    (ownerCutU2W9 25 1 2)[11]? = some state_u2snap25_1_11 := by decide +kernel
def u2snap25_1_11C0 : CutState := ⟨19,[4609,2562,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8708,8736]),(true,[9217,9218,9220,9248]),(true,[6148,6152,6160]),(true,[10244,10256,10272]),(false,[137,1033]),(false,[145,8209]),(false,[161,1057,8225]),(false,[]),(false,[138,1034,4106]),(false,[146,274,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
def u2snap25_1_11C1 : CutState := ⟨19,[4612,2562,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8736]),(true,[9217,9220,9248]),(true,[6152,6160]),(true,[10244,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034,4106]),(false,[146,274,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[2116]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
def u2snap25_1_11C2 : CutState := ⟨19,[4616,2562,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6148,6160]),(true,[10244,10256,10272]),(false,[137,1033]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034]),(false,[146,274,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,1096]),(false,[208]),(false,[1120])],4,10⟩
def u2snap25_1_11C3 : CutState := ⟨19,[2562,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6148,6152,6160]),(true,[10244,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034,4106]),(false,[146,274,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_11_children :
    frontier 4 1 state_u2snap25_1_11 = [u2snap25_1_11C0,u2snap25_1_11C1,u2snap25_1_11C2,u2snap25_1_11C3] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_11_child0 : cutEval 4 u2snap25_1_11C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_11_child1 : cutEval 4 u2snap25_1_11C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_11_child2 : cutEval 4 u2snap25_1_11C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_11_child3 : cutEval 4 u2snap25_1_11C3 = false := by decide +kernel
theorem cut_u2_25_1_11 : cutAt 4 (ownerCutU2W9 25 1 2) 11 = false := by
  unfold cutAt
  rw [u2snap25_1_11_exact]
  change cutEval 4 state_u2snap25_1_11 = false
  rw [← frontier_correct 4 1, u2snap25_1_11_children]
  simp [u2snap25_1_11_child0, u2snap25_1_11_child1, u2snap25_1_11_child2, u2snap25_1_11_child3]
#print axioms cut_u2_25_1_11
end ShanDenseSearch
