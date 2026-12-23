import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_2_2_2_0 : CutState := ⟨12,[10242,9232,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[1034,4106]),(false,[146,530,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036]),(false,[276,2068]),(false,[292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_2_2_2_0 : frontier 4 4 f2436_state_r9_0_2_2_2_2_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_2_0 : cutEval 4 f2436_state_r9_0_2_2_2_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_2_2_2_0]
  rfl
def f2436_state_r9_0_2_2_2_2_1 : CutState := ⟨12,[10244,9232,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[1034,4106]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[148,276]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_2_2_2_1 : frontier 4 1 f2436_state_r9_0_2_2_2_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_2_1 : cutEval 4 f2436_state_r9_0_2_2_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_2_2_1]
  rfl
def f2436_state_r9_0_2_2_2_2_2 : CutState := ⟨12,[10272,9232,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[1034,4106]),(false,[2066]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036]),(false,[276,2068]),(false,[164,292,1060]),(false,[196,324,2116,8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_2_2_2_2 : frontier 4 4 f2436_state_r9_0_2_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_2_2 : cutEval 4 f2436_state_r9_0_2_2_2_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_2_2_2_2]
  rfl
def f2436_state_r9_0_2_2_2_2_3 : CutState := ⟨12,[9232,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[1034,4106]),(false,[146,530,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r9_0_2_2_2_2_3 : frontier 4 1 f2436_state_r9_0_2_2_2_2_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_2_3 : cutEval 4 f2436_state_r9_0_2_2_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_2_2_3]
  rfl
def f2436_state_r9_0_2_2_2_2 : CutState := ⟨13,[9232,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[1034,4106]),(false,[146,530,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r9_0_2_2_2_2 : frontier 4 1 f2436_state_r9_0_2_2_2_2 = [f2436_state_r9_0_2_2_2_2_0, f2436_state_r9_0_2_2_2_2_1, f2436_state_r9_0_2_2_2_2_2, f2436_state_r9_0_2_2_2_2_3] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_2 : cutEval 4 f2436_state_r9_0_2_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_2_2]
  simp [f2436_done_r9_0_2_2_2_2_0, f2436_done_r9_0_2_2_2_2_1, f2436_done_r9_0_2_2_2_2_2, f2436_done_r9_0_2_2_2_2_3]
def f2436_state_r9_0_2_2_2_3_0 : CutState := ⟨12,[10242,9248,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[1034,4106]),(false,[530,1042]),(false,[162,546,4130]),(false,[4162]),(false,[140,1036]),(false,[276,8212]),(false,[292,2084]),(false,[324,2116,8260]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_2_2_2_3_0 : frontier 4 4 f2436_state_r9_0_2_2_2_3_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_3_0 : cutEval 4 f2436_state_r9_0_2_2_2_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_2_2_3_0]
  rfl
def f2436_state_r9_0_2_2_2_3_1 : CutState := ⟨12,[10244,9248,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[1034,4106]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,276,1044]),(false,[164,292]),(false,[196,324]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_2_2_2_3_1 : frontier 4 1 f2436_state_r9_0_2_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_3_1 : cutEval 4 f2436_state_r9_0_2_2_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_2_2_3_1]
  rfl
def f2436_state_r9_0_2_2_2_3_2 : CutState := ⟨12,[10256,9248,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[1034,4106]),(false,[530,1042]),(false,[2082]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044]),(false,[292,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_2_2_2_3_2 : frontier 4 4 f2436_state_r9_0_2_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_2_2_3_2 : cutEval 4 f2436_state_r9_0_2_2_2_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_2_2_3_2]
  rfl
end ShanDenseSearch
