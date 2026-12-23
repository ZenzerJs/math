import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block17
import F2436Rep9Block18
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_0_0_5 : CutState := ⟨13,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r9_0_2_0_0_5 : frontier 4 1 f2436_state_r9_0_2_0_0_5 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_5 : cutEval 4 f2436_state_r9_0_2_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_0_5]
  rfl
def f2436_state_r9_0_2_0_0 : CutState := ⟨14,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r9_0_2_0_0 : frontier 4 1 f2436_state_r9_0_2_0_0 = [f2436_state_r9_0_2_0_0_0, f2436_state_r9_0_2_0_0_1, f2436_state_r9_0_2_0_0_2, f2436_state_r9_0_2_0_0_3, f2436_state_r9_0_2_0_0_4, f2436_state_r9_0_2_0_0_5] := by decide +kernel
theorem f2436_done_r9_0_2_0_0 : cutEval 4 f2436_state_r9_0_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_0]
  simp [f2436_done_r9_0_2_0_0_0, f2436_done_r9_0_2_0_0_1, f2436_done_r9_0_2_0_0_2, f2436_done_r9_0_2_0_0_3, f2436_done_r9_0_2_0_0_4, f2436_done_r9_0_2_0_0_5]
def f2436_state_r9_0_2_0_1 : CutState := ⟨14,[4612,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r9_0_2_0_1 : frontier 4 3 f2436_state_r9_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_1 : cutEval 4 f2436_state_r9_0_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_0_1]
  rfl
def f2436_state_r9_0_2_0_2_0 : CutState := ⟨13,[9217,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r9_0_2_0_2_0 : frontier 4 4 f2436_state_r9_0_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_0 : cutEval 4 f2436_state_r9_0_2_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_0_2_0]
  rfl
def f2436_state_r9_0_2_0_2_1 : CutState := ⟨13,[9218,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138]),(false,[146,274,4114]),(false,[162,290,4130]),(false,[194,322,4162]),(false,[140,1036,2060]),(false,[532]),(false,[548]),(false,[]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_0_2_1 : frontier 4 3 f2436_state_r9_0_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_1 : cutEval 4 f2436_state_r9_0_2_0_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_0_2_1]
  rfl
def f2436_state_r9_0_2_0_2_2_0 : CutState := ⟨12,[10256,9220,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[274,1042]),(false,[290,8226]),(false,[322,8258]),(false,[140,2060]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_0_2_2_0 : frontier 4 4 f2436_state_r9_0_2_0_2_2_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_2_0 : cutEval 4 f2436_state_r9_0_2_0_2_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_0_2_2_0]
  rfl
def f2436_state_r9_0_2_0_2_2_1 : CutState := ⟨12,[10272,9220,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[274,8210]),(false,[290,1058]),(false,[322,8258]),(false,[140,2060]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[1120])],0,11⟩
theorem f2436_children_r9_0_2_0_2_2_1 : frontier 4 4 f2436_state_r9_0_2_0_2_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_2_1 : cutEval 4 f2436_state_r9_0_2_0_2_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_0_2_2_1]
  rfl
def f2436_state_r9_0_2_0_2_2_2 : CutState := ⟨12,[9220,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[274,1042,8210]),(false,[290,1058,8226]),(false,[322,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_0_2_2_2 : frontier 4 1 f2436_state_r9_0_2_0_2_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_2_2 : cutEval 4 f2436_state_r9_0_2_0_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_2_2_2]
  rfl
end ShanDenseSearch
