import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_4_1_1_1_0 : CutState := ⟨11,[145,10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[290,8226]),(false,[322,2114]),(false,[140,524,1036]),(false,[532,4116]),(false,[164,4132]),(false,[]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r12_0_2_4_1_1_1_0 : frontier 4 3 f2436_state_r12_0_2_4_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1_0 : cutEval 4 f2436_state_r12_0_2_4_1_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_4_1_1_1_0]
  rfl
def f2436_state_r12_0_2_4_1_1_1_1 : CutState := ⟨11,[529,10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[1034]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[4116]),(false,[164,1060]),(false,[]),(false,[2128]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_2_4_1_1_1_1 : frontier 4 2 f2436_state_r12_0_2_4_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1_1 : cutEval 4 f2436_state_r12_0_2_4_1_1_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_4_1_1_1_1]
  rfl
def f2436_state_r12_0_2_4_1_1_1_2 : CutState := ⟨11,[1041,10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,524,1036]),(false,[532,4116]),(false,[1060,4132]),(false,[]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r12_0_2_4_1_1_1_2 : frontier 4 1 f2436_state_r12_0_2_4_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1_2 : cutEval 4 f2436_state_r12_0_2_4_1_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_1_1_2]
  rfl
def f2436_state_r12_0_2_4_1_1_1_3 : CutState := ⟨11,[4113,10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[532]),(false,[164,1060,4132]),(false,[4164]),(false,[2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_0_2_4_1_1_1_3 : frontier 4 4 f2436_state_r12_0_2_4_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1_3 : cutEval 4 f2436_state_r12_0_2_4_1_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_4_1_1_1_3]
  rfl
def f2436_state_r12_0_2_4_1_1_1_4 : CutState := ⟨11,[8209,10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[1034]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[524,1036]),(false,[532,4116]),(false,[164,4132]),(false,[4164]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r12_0_2_4_1_1_1_4 : frontier 4 3 f2436_state_r12_0_2_4_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1_4 : cutEval 4 f2436_state_r12_0_2_4_1_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_4_1_1_1_4]
  rfl
def f2436_state_r12_0_2_4_1_1_1_5 : CutState := ⟨11,[10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[532,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_4_1_1_1_5 : frontier 4 4 f2436_state_r12_0_2_4_1_1_1_5 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1_5 : cutEval 4 f2436_state_r12_0_2_4_1_1_1_5 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_4_1_1_1_5]
  rfl
def f2436_state_r12_0_2_4_1_1_1 : CutState := ⟨12,[10244,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[532,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_4_1_1_1 : frontier 4 1 f2436_state_r12_0_2_4_1_1_1 = [f2436_state_r12_0_2_4_1_1_1_0, f2436_state_r12_0_2_4_1_1_1_1, f2436_state_r12_0_2_4_1_1_1_2, f2436_state_r12_0_2_4_1_1_1_3, f2436_state_r12_0_2_4_1_1_1_4, f2436_state_r12_0_2_4_1_1_1_5] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_1 : cutEval 4 f2436_state_r12_0_2_4_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_1_1]
  simp [f2436_done_r12_0_2_4_1_1_1_0, f2436_done_r12_0_2_4_1_1_1_1, f2436_done_r12_0_2_4_1_1_1_2, f2436_done_r12_0_2_4_1_1_1_3, f2436_done_r12_0_2_4_1_1_1_4, f2436_done_r12_0_2_4_1_1_1_5]
def f2436_state_r12_0_2_4_1_1_2 : CutState := ⟨12,[10256,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[290,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[532,4116]),(false,[]),(false,[2116,4164]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_2_4_1_1_2 : frontier 4 1 f2436_state_r12_0_2_4_1_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_2 : cutEval 4 f2436_state_r12_0_2_4_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_1_2]
  rfl
end ShanDenseSearch
