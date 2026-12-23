import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def state_snap25_1_3 : CutState := ⟨18,[1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4612,4616]),(true,[8705,8712,8720,8736]),(true,[9217,9224,9232,9248]),(true,[6148,6152]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,8226]),(false,[194,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
theorem snap25_1_3_exact :
    (ownerCutU3W9 25 1 2)[3]? = some state_snap25_1_3 := by decide +kernel
def snap25_1_3C0 : CutState := ⟨17,[2561,1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8712,8720,8736]),(true,[9217,9224,9232,9248]),(true,[6148,6152]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
def snap25_1_3C1 : CutState := ⟨17,[2564,1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[8705,8712,8720,8736]),(true,[9217,9224,9232,9248]),(true,[6152]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[]),(false,[]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
def snap25_1_3C2 : CutState := ⟨17,[2568,1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8705,8720,8736]),(true,[9217,9224,9232,9248]),(true,[6148]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,8226]),(false,[194,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,9⟩
def snap25_1_3C3 : CutState := ⟨17,[2576,1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8736]),(true,[9217,9224,9232,9248]),(true,[6148,6152]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,8210]),(false,[]),(false,[194,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,9⟩
def snap25_1_3C4 : CutState := ⟨17,[2592,1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8720]),(true,[9217,9224,9232,9248]),(true,[6148,6152]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[]),(false,[162,8226]),(false,[194,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,9⟩
def snap25_1_3C5 : CutState := ⟨17,[1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8720,8736]),(true,[9217,9224,9232,9248]),(true,[6148,6152]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,8226]),(false,[194,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
theorem snap25_1_3_children :
    frontier 4 1 state_snap25_1_3 = [snap25_1_3C0,snap25_1_3C1,snap25_1_3C2,snap25_1_3C3,snap25_1_3C4,snap25_1_3C5] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_3_child0 : cutEval 4 snap25_1_3C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_3_child1 : cutEval 4 snap25_1_3C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_3_child2 : cutEval 4 snap25_1_3C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_3_child3 : cutEval 4 snap25_1_3C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_3_child4 : cutEval 4 snap25_1_3C4 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem snap25_1_3_child5 : cutEval 4 snap25_1_3C5 = false := by decide +kernel
theorem cut_u3_25_1_3 : cutAt 4 (ownerCutU3W9 25 1 2) 3 = false := by
  unfold cutAt
  rw [snap25_1_3_exact]
  change cutEval 4 state_snap25_1_3 = false
  rw [← frontier_correct 4 1, snap25_1_3_children]
  simp [snap25_1_3_child0, snap25_1_3_child1, snap25_1_3_child2, snap25_1_3_child3, snap25_1_3_child4, snap25_1_3_child5]
#print axioms cut_u3_25_1_3
end ShanDenseSearch
