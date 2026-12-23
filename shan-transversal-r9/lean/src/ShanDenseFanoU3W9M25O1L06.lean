import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap25_1_6 : CutState := ⟨18,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4612,4616]),(true,[8705,8708,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
theorem snap25_1_6_exact :
    (ownerCutU3W9 25 1 2)[6]? = some state_snap25_1_6 := by decide +kernel
def snap25_1_6C0 : CutState := ⟨17,[2561,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8708,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[4162]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
def snap25_1_6C1 : CutState := ⟨17,[2564,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616]),(true,[8705,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[4114]),(false,[4130]),(false,[4162]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
def snap25_1_6C2 : CutState := ⟨17,[2568,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612]),(true,[8705,8708,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[2128]),(false,[2144])],5,9⟩
def snap25_1_6C3 : CutState := ⟨17,[2576,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8736]),(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[4130]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[2144])],5,9⟩
def snap25_1_6C4 : CutState := ⟨17,[2592,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8720]),(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[4114]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[2128]),(false,[224,352,1120,8288])],5,9⟩
def snap25_1_6C5 : CutState := ⟨17,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
theorem snap25_1_6_children :
    frontier 4 1 state_snap25_1_6 = [snap25_1_6C0,snap25_1_6C1,snap25_1_6C2,snap25_1_6C3,snap25_1_6C4,snap25_1_6C5] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_6_child0 : cutEval 4 snap25_1_6C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_6_child1 : cutEval 4 snap25_1_6C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_6_child2 : cutEval 4 snap25_1_6C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_6_child3 : cutEval 4 snap25_1_6C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_6_child4 : cutEval 4 snap25_1_6C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_6_child5 : cutEval 4 snap25_1_6C5 = false := by decide +kernel
theorem cut_u3_25_1_6 : cutAt 4 (ownerCutU3W9 25 1 2) 6 = false := by
  unfold cutAt
  rw [snap25_1_6_exact]
  change cutEval 4 state_snap25_1_6 = false
  rw [← frontier_correct 4 1, snap25_1_6_children]
  simp [snap25_1_6_child0, snap25_1_6_child1, snap25_1_6_child2, snap25_1_6_child3, snap25_1_6_child4, snap25_1_6_child5]
#print axioms cut_u3_25_1_6
end ShanDenseSearch
