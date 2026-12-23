import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_4_1_0 : CutState := ⟨13,[9217,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_1_0 : frontier 4 5 f2436_state_r9_0_2_4_1_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_0 : cutEval 4 f2436_state_r9_0_2_4_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_4_1_0]
  rfl
def f2436_state_r9_0_2_4_1_1 : CutState := ⟨13,[9218,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,2058]),(false,[2066]),(false,[162,290]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,1060]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_1_1 : frontier 4 5 f2436_state_r9_0_2_4_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_1 : cutEval 4 f2436_state_r9_0_2_4_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_4_1_1]
  rfl
def f2436_state_r9_0_2_4_1_2_0 : CutState := ⟨12,[10242,9232,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[162,290,1058]),(false,[194,322]),(false,[524,1036,2060,4108]),(false,[2068]),(false,[]),(false,[2116]),(false,[2128]),(false,[352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_1_2_0 : frontier 4 1 f2436_state_r9_0_2_4_1_2_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_2_0 : cutEval 4 f2436_state_r9_0_2_4_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_1_2_0]
  rfl
def f2436_state_r9_0_2_4_1_2_1 : CutState := ⟨12,[10244,9232,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[524,1036,4108]),(false,[532,4116]),(false,[1060]),(false,[4164]),(false,[2128]),(false,[352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_1_2_1 : frontier 4 4 f2436_state_r9_0_2_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_2_1 : cutEval 4 f2436_state_r9_0_2_4_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_4_1_2_1]
  rfl
def f2436_state_r9_0_2_4_1_2_2 : CutState := ⟨12,[9232,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[524,1036,2060,4108]),(false,[532,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_1_2_2 : frontier 4 1 f2436_state_r9_0_2_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_2_2 : cutEval 4 f2436_state_r9_0_2_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_1_2_2]
  rfl
def f2436_state_r9_0_2_4_1_2 : CutState := ⟨13,[9232,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[524,1036,2060,4108]),(false,[532,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_1_2 : frontier 4 1 f2436_state_r9_0_2_4_1_2 = [f2436_state_r9_0_2_4_1_2_0, f2436_state_r9_0_2_4_1_2_1, f2436_state_r9_0_2_4_1_2_2] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_2 : cutEval 4 f2436_state_r9_0_2_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_1_2]
  simp [f2436_done_r9_0_2_4_1_2_0, f2436_done_r9_0_2_4_1_2_1, f2436_done_r9_0_2_4_1_2_2]
def f2436_state_r9_0_2_4_1_3 : CutState := ⟨13,[9248,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[]),(false,[162,290]),(false,[194,322,2114,8258]),(false,[524,1036,2060,4108]),(false,[532]),(false,[164,4132]),(false,[2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r9_0_2_4_1_3 : frontier 4 1 f2436_state_r9_0_2_4_1_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_3 : cutEval 4 f2436_state_r9_0_2_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_1_3]
  rfl
def f2436_state_r9_0_2_4_1_4 : CutState := ⟨13,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_2_4_1_4 : frontier 4 1 f2436_state_r9_0_2_4_1_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_1_4 : cutEval 4 f2436_state_r9_0_2_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_1_4]
  rfl
end ShanDenseSearch
