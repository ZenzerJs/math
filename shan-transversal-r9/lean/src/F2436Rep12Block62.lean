import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block60
import F2436Rep12Block61
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_2_4_1 : CutState := ⟨14,[4610,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r12_1_2_4_1 : frontier 4 1 f2436_state_r12_1_2_4_1 = [f2436_state_r12_1_2_4_1_0, f2436_state_r12_1_2_4_1_1, f2436_state_r12_1_2_4_1_2, f2436_state_r12_1_2_4_1_3, f2436_state_r12_1_2_4_1_4] := by decide +kernel
theorem f2436_done_r12_1_2_4_1 : cutEval 4 f2436_state_r12_1_2_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_4_1]
  simp [f2436_done_r12_1_2_4_1_0, f2436_done_r12_1_2_4_1_1, f2436_done_r12_1_2_4_1_2, f2436_done_r12_1_2_4_1_3, f2436_done_r12_1_2_4_1_4]
def f2436_state_r12_1_2_4_2_0 : CutState := ⟨13,[6145,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,529,1041,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_1_2_4_2_0 : frontier 4 2 f2436_state_r12_1_2_4_2_0 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_0 : cutEval 4 f2436_state_r12_1_2_4_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_2_4_2_0]
  rfl
def f2436_state_r12_1_2_4_2_1_0_0 : CutState := ⟨11,[145,10241,6152,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,4129]),(false,[138,522,1034]),(false,[530,4114]),(false,[162,4130]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[164,292,8228]),(false,[324,2116]),(false,[2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_1_2_4_2_1_0_0 : frontier 4 3 f2436_state_r12_1_2_4_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_1_0_0 : cutEval 4 f2436_state_r12_1_2_4_2_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_2_4_2_1_0_0]
  rfl
def f2436_state_r12_1_2_4_2_1_0_1 : CutState := ⟨11,[273,10241,6152,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522]),(false,[530,4114]),(false,[162,1058,4130]),(false,[]),(false,[140]),(false,[2068]),(false,[164,292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r12_1_2_4_2_1_0_1 : frontier 4 2 f2436_state_r12_1_2_4_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_1_0_1 : cutEval 4 f2436_state_r12_1_2_4_2_1_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_2_4_2_1_0_1]
  rfl
def f2436_state_r12_1_2_4_2_1_0_2 : CutState := ⟨11,[529,10241,6152,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,4129]),(false,[138,522,1034]),(false,[4114]),(false,[162,1058]),(false,[]),(false,[140]),(false,[2068]),(false,[164,292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_1_2_4_2_1_0_2 : frontier 4 3 f2436_state_r12_1_2_4_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_1_0_2 : cutEval 4 f2436_state_r12_1_2_4_2_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_2_4_2_1_0_2]
  rfl
def f2436_state_r12_1_2_4_2_1_0_3 : CutState := ⟨11,[1041,10241,6152,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138,522,1034]),(false,[530,4114]),(false,[1058,4130]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[164,292]),(false,[2116]),(false,[2128]),(false,[352])],0,10⟩
theorem f2436_children_r12_1_2_4_2_1_0_3 : frontier 4 1 f2436_state_r12_1_2_4_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_1_0_3 : cutEval 4 f2436_state_r12_1_2_4_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_4_2_1_0_3]
  rfl
def f2436_state_r12_1_2_4_2_1_0_4 : CutState := ⟨11,[4113,10241,6152,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,1034]),(false,[530]),(false,[162,1058,4130]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[164,292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_1_2_4_2_1_0_4 : frontier 4 3 f2436_state_r12_1_2_4_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_1_0_4 : cutEval 4 f2436_state_r12_1_2_4_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_2_4_2_1_0_4]
  rfl
def f2436_state_r12_1_2_4_2_1_0_5 : CutState := ⟨11,[10241,6152,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,4129]),(false,[138,522,1034]),(false,[530,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[164,292,8228]),(false,[324,2116,8260]),(false,[2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_1_2_4_2_1_0_5 : frontier 4 1 f2436_state_r12_1_2_4_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_2_1_0_5 : cutEval 4 f2436_state_r12_1_2_4_2_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_4_2_1_0_5]
  rfl
end ShanDenseSearch
