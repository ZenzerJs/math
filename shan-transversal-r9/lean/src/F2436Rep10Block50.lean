import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block49
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_2_2_2_1_0_4 : CutState := ⟨11,[4113,10241,8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,10⟩
theorem f2436_children_r10_1_2_2_2_1_0_4 : frontier 4 3 f2436_state_r10_1_2_2_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_0_4 : cutEval 4 f2436_state_r10_1_2_2_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_2_2_2_1_0_4]
  rfl
def f2436_state_r10_1_2_2_2_1_0_5 : CutState := ⟨11,[10241,8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,4129]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_2_2_2_1_0_5 : frontier 4 1 f2436_state_r10_1_2_2_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_0_5 : cutEval 4 f2436_state_r10_1_2_2_2_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1_0_5]
  rfl
def f2436_state_r10_1_2_2_2_1_0 : CutState := ⟨12,[10241,8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_2_2_2_1_0 : frontier 4 1 f2436_state_r10_1_2_2_2_1_0 = [f2436_state_r10_1_2_2_2_1_0_0, f2436_state_r10_1_2_2_2_1_0_1, f2436_state_r10_1_2_2_2_1_0_2, f2436_state_r10_1_2_2_2_1_0_3, f2436_state_r10_1_2_2_2_1_0_4, f2436_state_r10_1_2_2_2_1_0_5] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_0 : cutEval 4 f2436_state_r10_1_2_2_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1_0]
  simp [f2436_done_r10_1_2_2_2_1_0_0, f2436_done_r10_1_2_2_2_1_0_1, f2436_done_r10_1_2_2_2_1_0_2, f2436_done_r10_1_2_2_2_1_0_3, f2436_done_r10_1_2_2_2_1_0_4, f2436_done_r10_1_2_2_2_1_0_5]
def f2436_state_r10_1_2_2_2_1_1 : CutState := ⟨12,[10244,8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[]),(false,[]),(false,[]),(false,[140,1036]),(false,[]),(false,[]),(false,[]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_2_2_2_1_1 : frontier 4 1 f2436_state_r10_1_2_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_1 : cutEval 4 f2436_state_r10_1_2_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1_1]
  rfl
def f2436_state_r10_1_2_2_2_1_2 : CutState := ⟨12,[10256,8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[]),(false,[194,1090,4162]),(false,[140,1036]),(false,[]),(false,[8228]),(false,[8260]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_2_2_2_1_2 : frontier 4 1 f2436_state_r10_1_2_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_2 : cutEval 4 f2436_state_r10_1_2_2_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1_2]
  rfl
def f2436_state_r10_1_2_2_2_1_3 : CutState := ⟨12,[10272,8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138,1034,4106]),(false,[]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,1036]),(false,[8212]),(false,[]),(false,[8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r10_1_2_2_2_1_3 : frontier 4 1 f2436_state_r10_1_2_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_3 : cutEval 4 f2436_state_r10_1_2_2_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1_3]
  rfl
def f2436_state_r10_1_2_2_2_1_4 : CutState := ⟨12,[8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_1_2_2_2_1_4 : frontier 4 1 f2436_state_r10_1_2_2_2_1_4 = [] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1_4 : cutEval 4 f2436_state_r10_1_2_2_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1_4]
  rfl
def f2436_state_r10_1_2_2_2_1 : CutState := ⟨13,[8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_1_2_2_2_1 : frontier 4 1 f2436_state_r10_1_2_2_2_1 = [f2436_state_r10_1_2_2_2_1_0, f2436_state_r10_1_2_2_2_1_1, f2436_state_r10_1_2_2_2_1_2, f2436_state_r10_1_2_2_2_1_3, f2436_state_r10_1_2_2_2_1_4] := by decide +kernel
theorem f2436_done_r10_1_2_2_2_1 : cutEval 4 f2436_state_r10_1_2_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_2_2_1]
  simp [f2436_done_r10_1_2_2_2_1_0, f2436_done_r10_1_2_2_2_1_1, f2436_done_r10_1_2_2_2_1_2, f2436_done_r10_1_2_2_2_1_3, f2436_done_r10_1_2_2_2_1_4]
end ShanDenseSearch
