import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap25_1_8 : CutState := ⟨20,[2576,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[137,4105]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2120,4168]),(false,[208,1104,8272]),(false,[])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_8_exact :
    (ownerCutU2W9 25 1 2)[8]? = some state_u2snap25_1_8 := by decide +kernel
def u2snap25_1_8C0 : CutState := ⟨19,[4609,2576,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[137]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[2120,4168]),(false,[208,1104,8272]),(false,[])],4,10⟩
def u2snap25_1_8C1 : CutState := ⟨19,[4610,2576,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6176]),(true,[10242,10244,10272]),(false,[137,4105]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,2058]),(false,[146,274,1042,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[2120,4168]),(false,[208,1104,8272]),(false,[])],4,10⟩
def u2snap25_1_8C2 : CutState := ⟨19,[4612,2576,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6176]),(true,[10242,10244,10272]),(false,[137,4105]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[2120,4168]),(false,[208,1104,8272]),(false,[])],4,10⟩
def u2snap25_1_8C3 : CutState := ⟨19,[2576,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[137,4105]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2120,4168]),(false,[208,1104,8272]),(false,[])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_8_children :
    frontier 4 1 state_u2snap25_1_8 = [u2snap25_1_8C0,u2snap25_1_8C1,u2snap25_1_8C2,u2snap25_1_8C3] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_8_child0 : cutEval 4 u2snap25_1_8C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_8_child1 : cutEval 4 u2snap25_1_8C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_8_child2 : cutEval 4 u2snap25_1_8C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_8_child3 : cutEval 4 u2snap25_1_8C3 = false := by decide +kernel
theorem cut_u2_25_1_8 : cutAt 4 (ownerCutU2W9 25 1 2) 8 = false := by
  unfold cutAt
  rw [u2snap25_1_8_exact]
  change cutEval 4 state_u2snap25_1_8 = false
  rw [← frontier_correct 4 1, u2snap25_1_8_children]
  simp [u2snap25_1_8_child0, u2snap25_1_8_child1, u2snap25_1_8_child2, u2snap25_1_8_child3]
#print axioms cut_u2_25_1_8
end ShanDenseSearch
