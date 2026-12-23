import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_4_2_1_0_2 : CutState := ⟨11,[1041,10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[1058,4130]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[292]),(false,[2116]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r12_0_2_4_2_1_0_2 : frontier 4 1 f2436_state_r12_0_2_4_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0_2 : cutEval 4 f2436_state_r12_0_2_4_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_2_1_0_2]
  rfl
def f2436_state_r12_0_2_4_2_1_0_3 : CutState := ⟨11,[4113,10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530]),(false,[162,1058,4130]),(false,[4162]),(false,[140]),(false,[2068]),(false,[292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_0_2_4_2_1_0_3 : frontier 4 3 f2436_state_r12_0_2_4_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0_3 : cutEval 4 f2436_state_r12_0_2_4_2_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_4_2_1_0_3]
  rfl
def f2436_state_r12_0_2_4_2_1_0_4 : CutState := ⟨11,[8209,10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[522,1034]),(false,[530,4114]),(false,[162,4130]),(false,[4162]),(false,[1036]),(false,[2068]),(false,[292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r12_0_2_4_2_1_0_4 : frontier 4 3 f2436_state_r12_0_2_4_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0_4 : cutEval 4 f2436_state_r12_0_2_4_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_4_2_1_0_4]
  rfl
def f2436_state_r12_0_2_4_2_1_0_5 : CutState := ⟨11,[10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036]),(false,[2068]),(false,[292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_4_2_1_0_5 : frontier 4 3 f2436_state_r12_0_2_4_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0_5 : cutEval 4 f2436_state_r12_0_2_4_2_1_0_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_4_2_1_0_5]
  rfl
def f2436_state_r12_0_2_4_2_1_0 : CutState := ⟨12,[10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036]),(false,[2068]),(false,[292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_4_2_1_0 : frontier 4 1 f2436_state_r12_0_2_4_2_1_0 = [f2436_state_r12_0_2_4_2_1_0_0, f2436_state_r12_0_2_4_2_1_0_1, f2436_state_r12_0_2_4_2_1_0_2, f2436_state_r12_0_2_4_2_1_0_3, f2436_state_r12_0_2_4_2_1_0_4, f2436_state_r12_0_2_4_2_1_0_5] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0 : cutEval 4 f2436_state_r12_0_2_4_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_2_1_0]
  simp [f2436_done_r12_0_2_4_2_1_0_0, f2436_done_r12_0_2_4_2_1_0_1, f2436_done_r12_0_2_4_2_1_0_2, f2436_done_r12_0_2_4_2_1_0_3, f2436_done_r12_0_2_4_2_1_0_4, f2436_done_r12_0_2_4_2_1_0_5]
def f2436_state_r12_0_2_4_2_1_1 : CutState := ⟨12,[10244,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_4_2_1_1 : frontier 4 1 f2436_state_r12_0_2_4_2_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_1 : cutEval 4 f2436_state_r12_0_2_4_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_2_1_1]
  rfl
def f2436_state_r12_0_2_4_2_1_2 : CutState := ⟨12,[10256,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[]),(false,[2114,4162]),(false,[140,1036]),(false,[]),(false,[292,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_2_4_2_1_2 : frontier 4 1 f2436_state_r12_0_2_4_2_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_2 : cutEval 4 f2436_state_r12_0_2_4_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_2_1_2]
  rfl
def f2436_state_r12_0_2_4_2_1_3 : CutState := ⟨12,[6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352])],1,11⟩
theorem f2436_children_r12_0_2_4_2_1_3 : frontier 4 1 f2436_state_r12_0_2_4_2_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_3 : cutEval 4 f2436_state_r12_0_2_4_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_2_1_3]
  rfl
end ShanDenseSearch
