import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_1 : CutState := ⟨18,[1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2576,2592]),(true,[4609,4624,4640]),(true,[8706,8708,8720,8736]),(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],6,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_1_exact :
    (ownerCutU3W9 24 1 2)[1]? = some state_snap24_1_1 := by decide +kernel
def snap24_1_1C0 : CutState := ⟨16,[4624,2561,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9218,9232]),(true,[6148,6152,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[2116]),(false,[208,1104,8272]),(false,[224,608,1120,4192])],4,8⟩
def snap24_1_1C1 : CutState := ⟨16,[4640,2561,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9248]),(true,[6148,6152,6160]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],4,8⟩
def snap24_1_1C2 : CutState := ⟨16,[2561,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],5,8⟩
def snap24_1_1C3 : CutState := ⟨16,[4609,2564,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9218,9232,9248]),(true,[6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],4,8⟩
def snap24_1_1C4 : CutState := ⟨16,[4624,2564,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8736]),(true,[9218,9232]),(true,[6145,6152,6176]),(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[546,4130]),(false,[]),(false,[140,268,4108,8204]),(false,[148,276,8212]),(false,[4132]),(false,[196,324,8260]),(false,[208,1104,8272]),(false,[224,608,1120,4192])],4,8⟩
def snap24_1_1C5 : CutState := ⟨16,[4640,2564,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720]),(true,[9218,9248]),(true,[6145,6152,6160]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,4114]),(false,[]),(false,[]),(false,[140,268,4108,8204]),(false,[4116]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],4,8⟩
def snap24_1_1C6 : CutState := ⟨16,[2564,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],5,8⟩
def snap24_1_1C7 : CutState := ⟨16,[4609,2576,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9218,9232,9248]),(true,[6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090]),(false,[140,268,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[]),(false,[208,1104,4176,8272]),(false,[608,4192])],4,8⟩
def snap24_1_1C8 : CutState := ⟨16,[4640,2576,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(true,[9218,9248]),(true,[6145,6148,6152]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[4116]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[])],4,8⟩
def snap24_1_1C9 : CutState := ⟨16,[2576,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,4176,8272]),(false,[608,4192])],5,8⟩
def snap24_1_1C10 : CutState := ⟨16,[4609,2592,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9232,9248]),(true,[6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[]),(false,[592,4176]),(false,[224,1120,4192,8288])],4,8⟩
def snap24_1_1C11 : CutState := ⟨16,[4624,2592,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(true,[9218,9232]),(true,[6145,6148,6152]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[4132]),(false,[196,324,2116,8260]),(false,[]),(false,[224,1120,4192])],4,8⟩
def snap24_1_1C12 : CutState := ⟨16,[2592,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,4176]),(false,[224,1120,4192,8288])],5,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_1_children :
    frontier 4 2 state_snap24_1_1 = [snap24_1_1C0,snap24_1_1C1,snap24_1_1C2,snap24_1_1C3,snap24_1_1C4,snap24_1_1C5,snap24_1_1C6,snap24_1_1C7,snap24_1_1C8,snap24_1_1C9,snap24_1_1C10,snap24_1_1C11,snap24_1_1C12] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child0 : cutEval 4 snap24_1_1C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child1 : cutEval 4 snap24_1_1C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child2 : cutEval 4 snap24_1_1C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child3 : cutEval 4 snap24_1_1C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child4 : cutEval 4 snap24_1_1C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child5 : cutEval 4 snap24_1_1C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child6 : cutEval 4 snap24_1_1C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child7 : cutEval 4 snap24_1_1C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child8 : cutEval 4 snap24_1_1C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child9 : cutEval 4 snap24_1_1C9 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child10 : cutEval 4 snap24_1_1C10 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child11 : cutEval 4 snap24_1_1C11 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_1_child12 : cutEval 4 snap24_1_1C12 = false := by decide +kernel
theorem cut_u3_24_1_1 : cutAt 4 (ownerCutU3W9 24 1 2) 1 = false := by
  unfold cutAt
  rw [snap24_1_1_exact]
  change cutEval 4 state_snap24_1_1 = false
  rw [← frontier_correct 4 2, snap24_1_1_children]
  simp [snap24_1_1_child0, snap24_1_1_child1, snap24_1_1_child2, snap24_1_1_child3, snap24_1_1_child4, snap24_1_1_child5, snap24_1_1_child6, snap24_1_1_child7, snap24_1_1_child8, snap24_1_1_child9, snap24_1_1_child10, snap24_1_1_child11, snap24_1_1_child12]
#print axioms cut_u3_24_1_1
end ShanDenseSearch
