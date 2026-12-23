import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_12 : CutState := ⟨18,[1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8708,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6145,6152,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_12_exact :
    (ownerCutU3W9 24 1 2)[12]? = some state_snap24_1_12 := by decide +kernel
def snap24_1_12C0 : CutState := ⟨16,[4640,2561,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9217,9224]),(true,[6152]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057]),(false,[138,4106,8202]),(false,[146]),(false,[162]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164]),(false,[]),(false,[208,1104]),(false,[224,1120,2144])],4,8⟩
def snap24_1_12C1 : CutState := ⟨16,[2561,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6152,6176]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,8⟩
def snap24_1_12C2 : CutState := ⟨16,[4609,2564,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8712,8720]),(true,[9217,9224,9232]),(true,[6152,6176]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[]),(false,[4130]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,8⟩
def snap24_1_12C3 : CutState := ⟨16,[4640,2564,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720]),(true,[9217,9224]),(true,[6145,6152]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[]),(false,[]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120,2144])],4,8⟩
def snap24_1_12C4 : CutState := ⟨16,[2564,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6145,6152,6176]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[4130]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,8⟩
def snap24_1_12C5 : CutState := ⟨16,[4609,2568,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720]),(true,[9217,9224,9232]),(true,[6176]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,4132]),(false,[4164]),(false,[2128]),(false,[608,2144,4192])],4,8⟩
def snap24_1_12C6 : CutState := ⟨16,[4640,2568,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9224]),(true,[6145]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146]),(false,[162]),(false,[194,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164]),(false,[196,4164]),(false,[]),(false,[2144])],4,8⟩
def snap24_1_12C7 : CutState := ⟨16,[2568,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9220,9224,9232]),(true,[6145,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[2128]),(false,[608,2144,4192])],5,8⟩
def snap24_1_12C8 : CutState := ⟨16,[4609,2576,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712]),(true,[9217,9224,9232]),(true,[6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,8210]),(false,[4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],4,8⟩
def snap24_1_12C9 : CutState := ⟨16,[4640,2576,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712]),(true,[9217,9224]),(true,[6145,6152]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146]),(false,[]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[196,4164]),(false,[208,1104]),(false,[2144])],4,8⟩
def snap24_1_12C10 : CutState := ⟨16,[2576,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712]),(true,[9217,9220,9224,9232]),(true,[6145,6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[4130]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],5,8⟩
def snap24_1_12C11 : CutState := ⟨16,[4609,2592,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9217,9224,9232]),(true,[6152]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057]),(false,[138,4106,8202]),(false,[]),(false,[162,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[4164]),(false,[2128]),(false,[224,1120,4192])],4,8⟩
def snap24_1_12C12 : CutState := ⟨16,[2592,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6145,6152]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[]),(false,[162,4130]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[2128]),(false,[224,1120,4192])],5,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_12_children :
    frontier 4 2 state_snap24_1_12 = [snap24_1_12C0,snap24_1_12C1,snap24_1_12C2,snap24_1_12C3,snap24_1_12C4,snap24_1_12C5,snap24_1_12C6,snap24_1_12C7,snap24_1_12C8,snap24_1_12C9,snap24_1_12C10,snap24_1_12C11,snap24_1_12C12] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child0 : cutEval 4 snap24_1_12C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child1 : cutEval 4 snap24_1_12C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child2 : cutEval 4 snap24_1_12C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child3 : cutEval 4 snap24_1_12C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child4 : cutEval 4 snap24_1_12C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child5 : cutEval 4 snap24_1_12C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child6 : cutEval 4 snap24_1_12C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child7 : cutEval 4 snap24_1_12C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child8 : cutEval 4 snap24_1_12C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child9 : cutEval 4 snap24_1_12C9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child10 : cutEval 4 snap24_1_12C10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child11 : cutEval 4 snap24_1_12C11 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_12_child12 : cutEval 4 snap24_1_12C12 = false := by decide +kernel
theorem cut_u3_24_1_12 : cutAt 4 (ownerCutU3W9 24 1 2) 12 = false := by
  unfold cutAt
  rw [snap24_1_12_exact]
  change cutEval 4 state_snap24_1_12 = false
  rw [← frontier_correct 4 2, snap24_1_12_children]
  simp [snap24_1_12_child0, snap24_1_12_child1, snap24_1_12_child2, snap24_1_12_child3, snap24_1_12_child4, snap24_1_12_child5, snap24_1_12_child6, snap24_1_12_child7, snap24_1_12_child8, snap24_1_12_child9, snap24_1_12_child10, snap24_1_12_child11, snap24_1_12_child12]
#print axioms cut_u3_24_1_12
end ShanDenseSearch
