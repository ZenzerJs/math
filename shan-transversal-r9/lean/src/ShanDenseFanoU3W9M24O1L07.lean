import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_7 : CutState := ⟨18,[1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2576,2592]),(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],6,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_7_exact :
    (ownerCutU3W9 24 1 2)[7]? = some state_snap24_1_7 := by decide +kernel
def snap24_1_7C0 : CutState := ⟨16,[4610,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C1 : CutState := ⟨16,[4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9218,9220]),(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C2 : CutState := ⟨16,[2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,8⟩
def snap24_1_7C3 : CutState := ⟨16,[4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C4 : CutState := ⟨16,[4610,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[]),(false,[]),(false,[]),(false,[140,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C5 : CutState := ⟨16,[2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,8⟩
def snap24_1_7C6 : CutState := ⟨16,[4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[])],4,8⟩
def snap24_1_7C7 : CutState := ⟨16,[4610,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[])],4,8⟩
def snap24_1_7C8 : CutState := ⟨16,[4612,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9218,9220]),(true,[6145,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,2060]),(false,[148,276,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,8272]),(false,[])],4,8⟩
def snap24_1_7C9 : CutState := ⟨16,[2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[])],5,8⟩
def snap24_1_7C10 : CutState := ⟨16,[4609,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C11 : CutState := ⟨16,[4610,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C12 : CutState := ⟨16,[4612,2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9218,9220]),(true,[6145,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[224,1120,8288])],4,8⟩
def snap24_1_7C13 : CutState := ⟨16,[2592,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120,8288])],5,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_7_children :
    frontier 4 2 state_snap24_1_7 = [snap24_1_7C0,snap24_1_7C1,snap24_1_7C2,snap24_1_7C3,snap24_1_7C4,snap24_1_7C5,snap24_1_7C6,snap24_1_7C7,snap24_1_7C8,snap24_1_7C9,snap24_1_7C10,snap24_1_7C11,snap24_1_7C12,snap24_1_7C13] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child0 : cutEval 4 snap24_1_7C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child1 : cutEval 4 snap24_1_7C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child2 : cutEval 4 snap24_1_7C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child3 : cutEval 4 snap24_1_7C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child4 : cutEval 4 snap24_1_7C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child5 : cutEval 4 snap24_1_7C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child6 : cutEval 4 snap24_1_7C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child7 : cutEval 4 snap24_1_7C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child8 : cutEval 4 snap24_1_7C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child9 : cutEval 4 snap24_1_7C9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child10 : cutEval 4 snap24_1_7C10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child11 : cutEval 4 snap24_1_7C11 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child12 : cutEval 4 snap24_1_7C12 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_7_child13 : cutEval 4 snap24_1_7C13 = false := by decide +kernel
theorem cut_u3_24_1_7 : cutAt 4 (ownerCutU3W9 24 1 2) 7 = false := by
  unfold cutAt
  rw [snap24_1_7_exact]
  change cutEval 4 state_snap24_1_7 = false
  rw [← frontier_correct 4 2, snap24_1_7_children]
  simp [snap24_1_7_child0, snap24_1_7_child1, snap24_1_7_child2, snap24_1_7_child3, snap24_1_7_child4, snap24_1_7_child5, snap24_1_7_child6, snap24_1_7_child7, snap24_1_7_child8, snap24_1_7_child9, snap24_1_7_child10, snap24_1_7_child11, snap24_1_7_child12, snap24_1_7_child13]
#print axioms cut_u3_24_1_7
end ShanDenseSearch
