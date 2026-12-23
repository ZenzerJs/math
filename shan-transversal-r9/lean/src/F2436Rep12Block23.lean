import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block21
import F2436Rep12Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_4_1_1_3 : CutState := ⟨12,[6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352])],1,11⟩
theorem f2436_children_r12_0_2_4_1_1_3 : frontier 4 1 f2436_state_r12_0_2_4_1_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1_3 : cutEval 4 f2436_state_r12_0_2_4_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_1_3]
  rfl
def f2436_state_r12_0_2_4_1_1 : CutState := ⟨13,[6152,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352])],1,11⟩
theorem f2436_children_r12_0_2_4_1_1 : frontier 4 1 f2436_state_r12_0_2_4_1_1 = [f2436_state_r12_0_2_4_1_1_0, f2436_state_r12_0_2_4_1_1_1, f2436_state_r12_0_2_4_1_1_2, f2436_state_r12_0_2_4_1_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_1 : cutEval 4 f2436_state_r12_0_2_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_1]
  simp [f2436_done_r12_0_2_4_1_1_0, f2436_done_r12_0_2_4_1_1_1, f2436_done_r12_0_2_4_1_1_2, f2436_done_r12_0_2_4_1_1_3]
def f2436_state_r12_0_2_4_1_2 : CutState := ⟨13,[6160,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,1041,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[162,290]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,4132]),(false,[2116,4164]),(false,[]),(false,[352])],1,11⟩
theorem f2436_children_r12_0_2_4_1_2 : frontier 4 1 f2436_state_r12_0_2_4_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_2 : cutEval 4 f2436_state_r12_0_2_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_2]
  rfl
def f2436_state_r12_0_2_4_1_3 : CutState := ⟨13,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r12_0_2_4_1_3 : frontier 4 1 f2436_state_r12_0_2_4_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_1_3 : cutEval 4 f2436_state_r12_0_2_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1_3]
  rfl
def f2436_state_r12_0_2_4_1 : CutState := ⟨14,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r12_0_2_4_1 : frontier 4 1 f2436_state_r12_0_2_4_1 = [f2436_state_r12_0_2_4_1_0, f2436_state_r12_0_2_4_1_1, f2436_state_r12_0_2_4_1_2, f2436_state_r12_0_2_4_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_4_1 : cutEval 4 f2436_state_r12_0_2_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_4_1]
  simp [f2436_done_r12_0_2_4_1_0, f2436_done_r12_0_2_4_1_1, f2436_done_r12_0_2_4_1_2, f2436_done_r12_0_2_4_1_3]
def f2436_state_r12_0_2_4_2_0 : CutState := ⟨13,[6146,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[530]),(false,[162,1058]),(false,[]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_2_4_2_0 : frontier 4 2 f2436_state_r12_0_2_4_2_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_0 : cutEval 4 f2436_state_r12_0_2_4_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_4_2_0]
  rfl
def f2436_state_r12_0_2_4_2_1_0_0 : CutState := ⟨11,[145,10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[162,4130]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[292,8228]),(false,[324,2116]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r12_0_2_4_2_1_0_0 : frontier 4 3 f2436_state_r12_0_2_4_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0_0 : cutEval 4 f2436_state_r12_0_2_4_2_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_4_2_1_0_0]
  rfl
def f2436_state_r12_0_2_4_2_1_0_1 : CutState := ⟨11,[529,10242,6152,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,522,1034]),(false,[4114]),(false,[162,1058]),(false,[]),(false,[1036]),(false,[2068]),(false,[292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_2_4_2_1_0_1 : frontier 4 2 f2436_state_r12_0_2_4_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_4_2_1_0_1 : cutEval 4 f2436_state_r12_0_2_4_2_1_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_4_2_1_0_1]
  rfl
end ShanDenseSearch
