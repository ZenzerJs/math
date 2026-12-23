import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_4_2_2_1 : CutState := ⟨12,[10244,9232,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[522,1034,2058,4106]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_2_2_1 : frontier 4 1 f2436_state_r9_0_2_4_2_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_2_2_1 : cutEval 4 f2436_state_r9_0_2_4_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_2_2_1]
  rfl
def f2436_state_r9_0_2_4_2_2_2 : CutState := ⟨12,[9232,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[522,1034,2058,4106]),(false,[530,2066,4114]),(false,[1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_2_2_2 : frontier 4 1 f2436_state_r9_0_2_4_2_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_2_2_2 : cutEval 4 f2436_state_r9_0_2_4_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_2_2_2]
  rfl
def f2436_state_r9_0_2_4_2_2 : CutState := ⟨13,[9232,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[522,1034,2058,4106]),(false,[530,2066,4114]),(false,[1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_2_2 : frontier 4 1 f2436_state_r9_0_2_4_2_2 = [f2436_state_r9_0_2_4_2_2_0, f2436_state_r9_0_2_4_2_2_1, f2436_state_r9_0_2_4_2_2_2] := by decide +kernel
theorem f2436_done_r9_0_2_4_2_2 : cutEval 4 f2436_state_r9_0_2_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_2_2]
  simp [f2436_done_r9_0_2_4_2_2_0, f2436_done_r9_0_2_4_2_2_1, f2436_done_r9_0_2_4_2_2_2]
def f2436_state_r9_0_2_4_2_3 : CutState := ⟨13,[9248,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[522,1034,2058,4106]),(false,[530]),(false,[162,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[164,292]),(false,[196,324,2116,8260]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r9_0_2_4_2_3 : frontier 4 1 f2436_state_r9_0_2_4_2_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_2_3 : cutEval 4 f2436_state_r9_0_2_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_2_3]
  rfl
def f2436_state_r9_0_2_4_2_4 : CutState := ⟨13,[4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_2_4_2_4 : frontier 4 1 f2436_state_r9_0_2_4_2_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_2_4 : cutEval 4 f2436_state_r9_0_2_4_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_2_4]
  rfl
def f2436_state_r9_0_2_4_2 : CutState := ⟨14,[4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_2_4_2 : frontier 4 1 f2436_state_r9_0_2_4_2 = [f2436_state_r9_0_2_4_2_0, f2436_state_r9_0_2_4_2_1, f2436_state_r9_0_2_4_2_2, f2436_state_r9_0_2_4_2_3, f2436_state_r9_0_2_4_2_4] := by decide +kernel
theorem f2436_done_r9_0_2_4_2 : cutEval 4 f2436_state_r9_0_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_2]
  simp [f2436_done_r9_0_2_4_2_0, f2436_done_r9_0_2_4_2_1, f2436_done_r9_0_2_4_2_2, f2436_done_r9_0_2_4_2_3, f2436_done_r9_0_2_4_2_4]
def f2436_state_r9_0_2_4_3_0 : CutState := ⟨13,[9217,4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,8260]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r9_0_2_4_3_0 : frontier 4 6 f2436_state_r9_0_2_4_3_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_3_0 : cutEval 4 f2436_state_r9_0_2_4_3_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r9_0_2_4_3_0]
  rfl
def f2436_state_r9_0_2_4_3_1 : CutState := ⟨13,[9218,4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,2058]),(false,[530,2066,4114]),(false,[162,290,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532]),(false,[292,1060,8228]),(false,[324,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_4_3_1 : frontier 4 3 f2436_state_r9_0_2_4_3_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_3_1 : cutEval 4 f2436_state_r9_0_2_4_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_4_3_1]
  rfl
end ShanDenseSearch
