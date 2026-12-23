import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap25_1_13 : CutState := ⟨18,[1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2576,2592]),(true,[4609,4640]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],6,9⟩
set_option maxHeartbeats 0 in
theorem snap25_1_13_exact :
    (ownerCutU3W9 25 1 2)[13]? = some state_snap25_1_13 := by decide +kernel
def snap25_1_13C0 : CutState := ⟨16,[4640,2561,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218]),(true,[6148,6152]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057]),(false,[138,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[578,4162]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[164,2084]),(false,[2116,4164]),(false,[1104]),(false,[224,1120])],4,9⟩
def snap25_1_13C1 : CutState := ⟨16,[2561,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6148,6152,6176]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],5,9⟩
def snap25_1_13C2 : CutState := ⟨16,[4609,2564,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720]),(true,[9217,9218,9232]),(true,[6152,6176]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],4,9⟩
def snap25_1_13C3 : CutState := ⟨16,[4640,2564,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9217,9218]),(true,[6145,6152]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[]),(false,[]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[]),(false,[164]),(false,[196,324,4164,8260]),(false,[1104]),(false,[224,1120])],4,9⟩
def snap25_1_13C4 : CutState := ⟨16,[2564,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9217,9218,9220,9232]),(true,[6145,6152,6176]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],5,9⟩
def snap25_1_13C5 : CutState := ⟨16,[4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(true,[9217,9218,9232]),(true,[6148,6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,4192])],4,9⟩
def snap25_1_13C6 : CutState := ⟨16,[4640,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(true,[9217,9218]),(true,[6145,6148,6152]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[])],4,9⟩
def snap25_1_13C7 : CutState := ⟨16,[2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(true,[9217,9218,9220,9232]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608,4192])],5,9⟩
def snap25_1_13C8 : CutState := ⟨16,[4609,2592,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9232]),(true,[6148,6152]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057]),(false,[138,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[164,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120,4192])],4,9⟩
def snap25_1_13C9 : CutState := ⟨16,[2592,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6145,6148,6152]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,4129]),(false,[138,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[164,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120,4192])],5,9⟩
set_option maxHeartbeats 0 in
theorem snap25_1_13_children :
    frontier 4 2 state_snap25_1_13 = [snap25_1_13C0,snap25_1_13C1,snap25_1_13C2,snap25_1_13C3,snap25_1_13C4,snap25_1_13C5,snap25_1_13C6,snap25_1_13C7,snap25_1_13C8,snap25_1_13C9] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child0 : cutEval 4 snap25_1_13C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child1 : cutEval 4 snap25_1_13C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child2 : cutEval 4 snap25_1_13C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child3 : cutEval 4 snap25_1_13C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child4 : cutEval 4 snap25_1_13C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child5 : cutEval 4 snap25_1_13C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child6 : cutEval 4 snap25_1_13C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child7 : cutEval 4 snap25_1_13C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child8 : cutEval 4 snap25_1_13C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_13_child9 : cutEval 4 snap25_1_13C9 = false := by decide +kernel
theorem cut_u3_25_1_13 : cutAt 4 (ownerCutU3W9 25 1 2) 13 = false := by
  unfold cutAt
  rw [snap25_1_13_exact]
  change cutEval 4 state_snap25_1_13 = false
  rw [← frontier_correct 4 2, snap25_1_13_children]
  simp [snap25_1_13_child0, snap25_1_13_child1, snap25_1_13_child2, snap25_1_13_child3, snap25_1_13_child4, snap25_1_13_child5, snap25_1_13_child6, snap25_1_13_child7, snap25_1_13_child8, snap25_1_13_child9]
#print axioms cut_u3_25_1_13
end ShanDenseSearch
