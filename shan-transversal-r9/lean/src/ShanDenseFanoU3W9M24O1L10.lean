import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap24_1_10 : CutState := ⟨18,[1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],6,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_10_exact :
    (ownerCutU3W9 24 1 2)[10]? = some state_snap24_1_10 := by decide +kernel
def snap24_1_10C0 : CutState := ⟨16,[4624,2561,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218]),(true,[6148,6152]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[578,4162]),(false,[140,268,2060,4108,8204]),(false,[148,2068]),(false,[]),(false,[2116,4164]),(false,[208,1104]),(false,[1120])],4,8⟩
def snap24_1_10C1 : CutState := ⟨16,[2561,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6148,6152,6160]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[578,4162]),(false,[140,268,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],5,8⟩
def snap24_1_10C2 : CutState := ⟨16,[4609,2564,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8736]),(true,[9217,9218,9248]),(true,[6152,6160]),(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],4,8⟩
def snap24_1_10C3 : CutState := ⟨16,[4624,2564,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9218]),(true,[6145,6152]),(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148]),(false,[]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[1120])],4,8⟩
def snap24_1_10C4 : CutState := ⟨16,[2564,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9218,9220,9248]),(true,[6145,6152,6160]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],5,8⟩
def snap24_1_10C5 : CutState := ⟨16,[4609,2576,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9248]),(true,[6148,6152]),(true,[10241,10244,10248,10272]),(false,[145,1041]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,1104,4176]),(false,[])],4,8⟩
def snap24_1_10C6 : CutState := ⟨16,[2576,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6145,6148,6152]),(true,[10241,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[])],5,8⟩
def snap24_1_10C7 : CutState := ⟨16,[4609,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(true,[9217,9218,9248]),(true,[6148,6152,6160]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592,4176]),(false,[1120,8288])],4,8⟩
def snap24_1_10C8 : CutState := ⟨16,[4624,2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(true,[9217,9218]),(true,[6145,6148,6152]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[1120])],4,8⟩
def snap24_1_10C9 : CutState := ⟨16,[2592,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(true,[9217,9218,9220,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,4176]),(false,[1120,8288])],5,8⟩
set_option maxHeartbeats 0 in
theorem snap24_1_10_children :
    frontier 4 2 state_snap24_1_10 = [snap24_1_10C0,snap24_1_10C1,snap24_1_10C2,snap24_1_10C3,snap24_1_10C4,snap24_1_10C5,snap24_1_10C6,snap24_1_10C7,snap24_1_10C8,snap24_1_10C9] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child0 : cutEval 4 snap24_1_10C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child1 : cutEval 4 snap24_1_10C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child2 : cutEval 4 snap24_1_10C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child3 : cutEval 4 snap24_1_10C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child4 : cutEval 4 snap24_1_10C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child5 : cutEval 4 snap24_1_10C5 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child6 : cutEval 4 snap24_1_10C6 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child7 : cutEval 4 snap24_1_10C7 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child8 : cutEval 4 snap24_1_10C8 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap24_1_10_child9 : cutEval 4 snap24_1_10C9 = false := by decide +kernel
theorem cut_u3_24_1_10 : cutAt 4 (ownerCutU3W9 24 1 2) 10 = false := by
  unfold cutAt
  rw [snap24_1_10_exact]
  change cutEval 4 state_snap24_1_10 = false
  rw [← frontier_correct 4 2, snap24_1_10_children]
  simp [snap24_1_10_child0, snap24_1_10_child1, snap24_1_10_child2, snap24_1_10_child3, snap24_1_10_child4, snap24_1_10_child5, snap24_1_10_child6, snap24_1_10_child7, snap24_1_10_child8, snap24_1_10_child9]
#print axioms cut_u3_24_1_10
end ShanDenseSearch
