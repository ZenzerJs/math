import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_9 : CutState := ⟨18,[1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4624]),(true,[8705,8708,8712,8736]),(true,[9217,9220,9224,9248]),(true,[6145,6152,6160]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_9_exact :
    (ownerCutU3W9 24 1 2)[9]? = some state_snap24_1_9 := by decide +kernel
def snap24_1_9C0 : CutState := ⟨16,[4624,2561,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9217,9224]),(true,[6152]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[146]),(false,[162]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148]),(false,[]),(false,[]),(false,[208,1104,2128]),(false,[224,1120])],4,8⟩
def snap24_1_9C1 : CutState := ⟨16,[2561,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9217,9220,9224,9248]),(true,[6152,6160]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,8⟩
def snap24_1_9C2 : CutState := ⟨16,[4609,2564,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8712,8736]),(true,[9217,9224,9248]),(true,[6152,6160]),(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[4114]),(false,[]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,8⟩
def snap24_1_9C3 : CutState := ⟨16,[4624,2564,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8736]),(true,[9217,9224]),(true,[6145,6152]),(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[148]),(false,[]),(false,[196,4164]),(false,[208,1104,2128]),(false,[224,1120])],4,8⟩
def snap24_1_9C4 : CutState := ⟨16,[2564,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8736]),(true,[9217,9220,9224,9248]),(true,[6145,6152,6160]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[4114]),(false,[]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,8⟩
def snap24_1_9C5 : CutState := ⟨16,[4609,2568,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8736]),(true,[9217,9224,9248]),(true,[6160]),(true,[10241,10244,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[592,2128,4176]),(false,[2144])],4,8⟩
def snap24_1_9C6 : CutState := ⟨16,[4624,2568,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9224]),(true,[6145]),(true,[10241,10244,10272]),(false,[145,1041,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146]),(false,[162]),(false,[194,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148]),(false,[]),(false,[196,4164]),(false,[2128]),(false,[])],4,8⟩
def snap24_1_9C7 : CutState := ⟨16,[2568,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9220,9224,9248]),(true,[6145,6160]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[592,2128,4176]),(false,[2144])],5,8⟩
def snap24_1_9C8 : CutState := ⟨16,[4609,2576,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9217,9224,9248]),(true,[6152]),(true,[10241,10244,10248,10272]),(false,[145,1041]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[208,1104,4176]),(false,[2144])],4,8⟩
def snap24_1_9C9 : CutState := ⟨16,[2576,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8736]),(true,[9217,9220,9224,9248]),(true,[6145,6152]),(true,[10241,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,1104,4176]),(false,[2144])],5,8⟩
def snap24_1_9C10 : CutState := ⟨16,[4609,2592,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712]),(true,[9217,9224,9248]),(true,[6152,6160]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106,8202]),(false,[4114]),(false,[162,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],4,8⟩
def snap24_1_9C11 : CutState := ⟨16,[4624,2592,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712]),(true,[9217,9224]),(true,[6145,6152]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[162]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[196,4164]),(false,[2128]),(false,[224,1120])],4,8⟩
def snap24_1_9C12 : CutState := ⟨16,[2592,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712]),(true,[9217,9220,9224,9248]),(true,[6145,6152,6160]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[196,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],5,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_9_children :
    frontier 4 2 state_snap24_1_9 = [snap24_1_9C0,snap24_1_9C1,snap24_1_9C2,snap24_1_9C3,snap24_1_9C4,snap24_1_9C5,snap24_1_9C6,snap24_1_9C7,snap24_1_9C8,snap24_1_9C9,snap24_1_9C10,snap24_1_9C11,snap24_1_9C12] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child0 : cutEval 4 snap24_1_9C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child1 : cutEval 4 snap24_1_9C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child2 : cutEval 4 snap24_1_9C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child3 : cutEval 4 snap24_1_9C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child4 : cutEval 4 snap24_1_9C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child5 : cutEval 4 snap24_1_9C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child6 : cutEval 4 snap24_1_9C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child7 : cutEval 4 snap24_1_9C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child8 : cutEval 4 snap24_1_9C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child9 : cutEval 4 snap24_1_9C9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child10 : cutEval 4 snap24_1_9C10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child11 : cutEval 4 snap24_1_9C11 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_9_child12 : cutEval 4 snap24_1_9C12 = false := by decide +kernel
theorem cut_u3_24_1_9 : cutAt 4 (ownerCutU3W9 24 1 2) 9 = false := by
  unfold cutAt
  rw [snap24_1_9_exact]
  change cutEval 4 state_snap24_1_9 = false
  rw [← frontier_correct 4 2, snap24_1_9_children]
  simp [snap24_1_9_child0, snap24_1_9_child1, snap24_1_9_child2, snap24_1_9_child3, snap24_1_9_child4, snap24_1_9_child5, snap24_1_9_child6, snap24_1_9_child7, snap24_1_9_child8, snap24_1_9_child9, snap24_1_9_child10, snap24_1_9_child11, snap24_1_9_child12]
#print axioms cut_u3_24_1_9
end ShanDenseSearch
