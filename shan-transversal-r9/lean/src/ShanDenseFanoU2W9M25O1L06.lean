import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap25_1_6 : CutState := ⟨20,[2562,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[4609,4612]),(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[137,4105]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_6_exact :
    (ownerCutU2W9 25 1 2)[6]? = some state_u2snap25_1_6 := by decide +kernel
def u2snap25_1_6C0 : CutState := ⟨19,[4609,2562,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[137]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,10⟩
def u2snap25_1_6C1 : CutState := ⟨19,[4612,2562,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[137,4105]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[4162]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[2116]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,10⟩
def u2snap25_1_6C2 : CutState := ⟨19,[2562,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[137,4105]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_6_children :
    frontier 4 1 state_u2snap25_1_6 = [u2snap25_1_6C0,u2snap25_1_6C1,u2snap25_1_6C2] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_6_child0 : cutEval 4 u2snap25_1_6C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_6_child1 : cutEval 4 u2snap25_1_6C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_6_child2 : cutEval 4 u2snap25_1_6C2 = false := by decide +kernel
theorem cut_u2_25_1_6 : cutAt 4 (ownerCutU2W9 25 1 2) 6 = false := by
  unfold cutAt
  rw [u2snap25_1_6_exact]
  change cutEval 4 state_u2snap25_1_6 = false
  rw [← frontier_correct 4 1, u2snap25_1_6_children]
  simp [u2snap25_1_6_child0, u2snap25_1_6_child1, u2snap25_1_6_child2]
#print axioms cut_u2_25_1_6
end ShanDenseSearch
