import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block19
import F2436Rep12Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_4_0_2_2 : CutState := ⟨12,[10256,6152,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[290,8226]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[532,4116]),(false,[292,8228]),(false,[196,2116,4164]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_2_4_0_2_2 : frontier 4 4 f2436_state_r12_0_2_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_0_2_2 : cutEval 4 f2436_state_r12_0_2_4_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_4_0_2_2]
  rfl
def f2436_state_r12_0_2_4_0_2_3 : CutState := ⟨12,[6152,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352])],1,11⟩
theorem f2436_children_r12_0_2_4_0_2_3 : frontier 4 1 f2436_state_r12_0_2_4_0_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_0_2_3 : cutEval 4 f2436_state_r12_0_2_4_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_0_2_3]
  rfl
def f2436_state_r12_0_2_4_0_2 : CutState := ⟨13,[6152,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352])],1,11⟩
theorem f2436_children_r12_0_2_4_0_2 : frontier 4 1 f2436_state_r12_0_2_4_0_2 = [f2436_state_r12_0_2_4_0_2_0, f2436_state_r12_0_2_4_0_2_1, f2436_state_r12_0_2_4_0_2_2, f2436_state_r12_0_2_4_0_2_3] := by decide +kernel
theorem f2436_done_r12_0_2_4_0_2 : cutEval 4 f2436_state_r12_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_0_2]
  simp [f2436_done_r12_0_2_4_0_2_0, f2436_done_r12_0_2_4_0_2_1, f2436_done_r12_0_2_4_0_2_2, f2436_done_r12_0_2_4_0_2_3]
def f2436_state_r12_0_2_4_0_3 : CutState := ⟨13,[6160,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[]),(false,[352])],1,11⟩
theorem f2436_children_r12_0_2_4_0_3 : frontier 4 2 f2436_state_r12_0_2_4_0_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_0_3 : cutEval 4 f2436_state_r12_0_2_4_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_4_0_3]
  rfl
def f2436_state_r12_0_2_4_0_4 : CutState := ⟨13,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r12_0_2_4_0_4 : frontier 4 1 f2436_state_r12_0_2_4_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_0_4 : cutEval 4 f2436_state_r12_0_2_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_0_4]
  rfl
def f2436_state_r12_0_2_4_0 : CutState := ⟨14,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r12_0_2_4_0 : frontier 4 1 f2436_state_r12_0_2_4_0 = [f2436_state_r12_0_2_4_0_0, f2436_state_r12_0_2_4_0_1, f2436_state_r12_0_2_4_0_2, f2436_state_r12_0_2_4_0_3, f2436_state_r12_0_2_4_0_4] := by decide +kernel
theorem f2436_done_r12_0_2_4_0 : cutEval 4 f2436_state_r12_0_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_0]
  simp [f2436_done_r12_0_2_4_0_0, f2436_done_r12_0_2_4_0_1, f2436_done_r12_0_2_4_0_2, f2436_done_r12_0_2_4_0_3, f2436_done_r12_0_2_4_0_4]
def f2436_state_r12_0_2_4_1_0 : CutState := ⟨13,[6148,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290]),(false,[194,322,2114]),(false,[140,524,1036]),(false,[532]),(false,[164,1060]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_2_4_1_0 : frontier 4 2 f2436_state_r12_0_2_4_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_0 : cutEval 4 f2436_state_r12_0_2_4_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_4_1_0]
  rfl
def f2436_state_r12_0_2_4_1_1_0 : CutState := ⟨12,[10242,6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[162,290,1058]),(false,[194,322]),(false,[140,524,1036]),(false,[2068]),(false,[]),(false,[2116]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_4_1_1_0 : frontier 4 1 f2436_state_r12_0_2_4_1_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_0 : cutEval 4 f2436_state_r12_0_2_4_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_1_0]
  rfl
end ShanDenseSearch
