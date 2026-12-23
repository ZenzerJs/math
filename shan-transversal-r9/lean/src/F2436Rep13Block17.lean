import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_2_4_0_0 : CutState := ⟨13,[9217,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_4_0_0 : frontier 4 6 f2436_state_r13_0_2_4_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_0_0 : cutEval 4 f2436_state_r13_0_2_4_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_4_0_0]
  rfl
def f2436_state_r13_0_2_4_0_1 : CutState := ⟨13,[9218,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,1060,8228]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_4_0_1 : frontier 4 6 f2436_state_r13_0_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_0_1 : cutEval 4 f2436_state_r13_0_2_4_0_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_4_0_1]
  rfl
def f2436_state_r13_0_2_4_0_2 : CutState := ⟨13,[9220,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_4_0_2 : frontier 4 6 f2436_state_r13_0_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_0_2 : cutEval 4 f2436_state_r13_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_4_0_2]
  rfl
def f2436_state_r13_0_2_4_0_3 : CutState := ⟨13,[9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_4_0_3 : frontier 4 4 f2436_state_r13_0_2_4_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_0_3 : cutEval 4 f2436_state_r13_0_2_4_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_2_4_0_3]
  rfl
def f2436_state_r13_0_2_4_0_4 : CutState := ⟨13,[9248,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r13_0_2_4_0_4 : frontier 4 1 f2436_state_r13_0_2_4_0_4 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_0_4 : cutEval 4 f2436_state_r13_0_2_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_4_0_4]
  rfl
def f2436_state_r13_0_2_4_0_5 : CutState := ⟨13,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r13_0_2_4_0_5 : frontier 4 1 f2436_state_r13_0_2_4_0_5 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_0_5 : cutEval 4 f2436_state_r13_0_2_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_4_0_5]
  rfl
def f2436_state_r13_0_2_4_0 : CutState := ⟨14,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r13_0_2_4_0 : frontier 4 1 f2436_state_r13_0_2_4_0 = [f2436_state_r13_0_2_4_0_0, f2436_state_r13_0_2_4_0_1, f2436_state_r13_0_2_4_0_2, f2436_state_r13_0_2_4_0_3, f2436_state_r13_0_2_4_0_4, f2436_state_r13_0_2_4_0_5] := by decide +kernel
theorem f2436_done_r13_0_2_4_0 : cutEval 4 f2436_state_r13_0_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_4_0]
  simp [f2436_done_r13_0_2_4_0_0, f2436_done_r13_0_2_4_0_1, f2436_done_r13_0_2_4_0_2, f2436_done_r13_0_2_4_0_3, f2436_done_r13_0_2_4_0_4, f2436_done_r13_0_2_4_0_5]
def f2436_state_r13_0_2_4_1_0 : CutState := ⟨13,[9217,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_4_1_0 : frontier 4 6 f2436_state_r13_0_2_4_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_4_1_0 : cutEval 4 f2436_state_r13_0_2_4_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_4_1_0]
  rfl
end ShanDenseSearch
