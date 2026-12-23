import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_0 : CutState := ⟨18,[1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4616,4624,4640]),(true,[8708,8712,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_0_exact :
    (ownerCutU3W9 24 1 2)[0]? = some state_snap24_1_0 := by decide +kernel
def snap24_1_0C0 : CutState := ⟨16,[4609,2568,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9224,9232,9248]),(true,[6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],4,8⟩
def snap24_1_0C1 : CutState := ⟨16,[4624,2568,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8736]),(true,[9224,9232]),(true,[6145,6176]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,8258]),(false,[140,268,1036,4108,8204]),(false,[148]),(false,[4132]),(false,[]),(false,[2128]),(false,[608,2144,4192])],4,8⟩
def snap24_1_0C2 : CutState := ⟨16,[4640,2568,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720]),(true,[9224,9248]),(true,[6145,6160]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,8258]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[164]),(false,[]),(false,[592,2128,4176]),(false,[2144])],4,8⟩
def snap24_1_0C3 : CutState := ⟨16,[2568,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,8⟩
def snap24_1_0C4 : CutState := ⟨16,[4609,2576,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9224,9232,9248]),(true,[6152,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],4,8⟩
def snap24_1_0C5 : CutState := ⟨16,[4616,2576,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,8202]),(false,[146,4114,8210]),(false,[4130]),(false,[194,8258]),(false,[140,268,1036,2060,8204]),(false,[148,4116]),(false,[]),(false,[]),(false,[208,1104,4176]),(false,[608,2144,4192])],4,8⟩
def snap24_1_0C6 : CutState := ⟨16,[4640,2576,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712]),(true,[9224,9248]),(true,[6145,6152]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,4114]),(false,[]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[4116]),(false,[]),(false,[]),(false,[208,1104,4176]),(false,[2144])],4,8⟩
def snap24_1_0C7 : CutState := ⟨16,[2576,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[4130]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,8⟩
def snap24_1_0C8 : CutState := ⟨16,[4609,2592,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9224,9232,9248]),(true,[6152,6160]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057]),(false,[138,4106,8202]),(false,[4114]),(false,[162,4130,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,8⟩
def snap24_1_0C9 : CutState := ⟨16,[4616,2592,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720]),(true,[9220,9224,9232,9248]),(true,[6145,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,8202]),(false,[4114]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,1120,4192])],4,8⟩
def snap24_1_0C10 : CutState := ⟨16,[4624,2592,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712]),(true,[9224,9232]),(true,[6145,6152]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[]),(false,[162,4130]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[4132]),(false,[]),(false,[2128]),(false,[224,1120,4192])],4,8⟩
def snap24_1_0C11 : CutState := ⟨16,[2592,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9220,9224,9232,9248]),(true,[6145,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[4114]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_0_children :
    frontier 4 2 state_snap24_1_0 = [snap24_1_0C0,snap24_1_0C1,snap24_1_0C2,snap24_1_0C3,snap24_1_0C4,snap24_1_0C5,snap24_1_0C6,snap24_1_0C7,snap24_1_0C8,snap24_1_0C9,snap24_1_0C10,snap24_1_0C11] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child0 : cutEval 4 snap24_1_0C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child1 : cutEval 4 snap24_1_0C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child2 : cutEval 4 snap24_1_0C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child3 : cutEval 4 snap24_1_0C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child4 : cutEval 4 snap24_1_0C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child5 : cutEval 4 snap24_1_0C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child6 : cutEval 4 snap24_1_0C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child7 : cutEval 4 snap24_1_0C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child8 : cutEval 4 snap24_1_0C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child9 : cutEval 4 snap24_1_0C9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child10 : cutEval 4 snap24_1_0C10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_0_child11 : cutEval 4 snap24_1_0C11 = false := by decide +kernel
theorem cut_u3_24_1_0 : cutAt 4 (ownerCutU3W9 24 1 2) 0 = false := by
  unfold cutAt
  rw [snap24_1_0_exact]
  change cutEval 4 state_snap24_1_0 = false
  rw [← frontier_correct 4 2, snap24_1_0_children]
  simp [snap24_1_0_child0, snap24_1_0_child1, snap24_1_0_child2, snap24_1_0_child3, snap24_1_0_child4, snap24_1_0_child5, snap24_1_0_child6, snap24_1_0_child7, snap24_1_0_child8, snap24_1_0_child9, snap24_1_0_child10, snap24_1_0_child11]
#print axioms cut_u3_24_1_0
end ShanDenseSearch
