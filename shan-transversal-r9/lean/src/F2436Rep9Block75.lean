import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block74
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_1_2_4_0_1 : CutState := ⟨13,[9218,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530,4114]),(false,[162,4130]),(false,[194,578,4162]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,292,8228]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_1_2_4_0_1 : frontier 4 1 f2436_state_r9_1_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_0_1 : cutEval 4 f2436_state_r9_1_2_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_2_4_0_1]
  rfl
def f2436_state_r9_1_2_4_0_2 : CutState := ⟨13,[9232,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244]),(false,[145,273,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[524,1036,2060,4108]),(false,[2068,4116]),(false,[292,8228]),(false,[2116,4164]),(false,[2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r9_1_2_4_0_2 : frontier 4 6 f2436_state_r9_1_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_0_2 : cutEval 4 f2436_state_r9_1_2_4_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r9_1_2_4_0_2]
  rfl
def f2436_state_r9_1_2_4_0_3 : CutState := ⟨13,[9248,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[530]),(false,[162,4130]),(false,[194,578,1090,4162]),(false,[524,1036,2060,4108]),(false,[]),(false,[164,292,4132]),(false,[2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r9_1_2_4_0_3 : frontier 4 1 f2436_state_r9_1_2_4_0_3 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_0_3 : cutEval 4 f2436_state_r9_1_2_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_2_4_0_3]
  rfl
def f2436_state_r9_1_2_4_0_4 : CutState := ⟨13,[4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_1_2_4_0_4 : frontier 4 1 f2436_state_r9_1_2_4_0_4 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_0_4 : cutEval 4 f2436_state_r9_1_2_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_2_4_0_4]
  rfl
def f2436_state_r9_1_2_4_0 : CutState := ⟨14,[4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_1_2_4_0 : frontier 4 1 f2436_state_r9_1_2_4_0 = [f2436_state_r9_1_2_4_0_0, f2436_state_r9_1_2_4_0_1, f2436_state_r9_1_2_4_0_2, f2436_state_r9_1_2_4_0_3, f2436_state_r9_1_2_4_0_4] := by decide +kernel
theorem f2436_done_r9_1_2_4_0 : cutEval 4 f2436_state_r9_1_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_2_4_0]
  simp [f2436_done_r9_1_2_4_0_0, f2436_done_r9_1_2_4_0_1, f2436_done_r9_1_2_4_0_2, f2436_done_r9_1_2_4_0_3, f2436_done_r9_1_2_4_0_4]
def f2436_state_r9_1_2_4_1 : CutState := ⟨14,[4610,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_1_2_4_1 : frontier 4 5 f2436_state_r9_1_2_4_1 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_1 : cutEval 4 f2436_state_r9_1_2_4_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_2_4_1]
  rfl
def f2436_state_r9_1_2_4_2_0 : CutState := ⟨13,[9218,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[530,4114]),(false,[162,4130]),(false,[194,578,4162]),(false,[140,1036,2060]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_1_2_4_2_0 : frontier 4 2 f2436_state_r9_1_2_4_2_0 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_2_0 : cutEval 4 f2436_state_r9_1_2_4_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_1_2_4_2_0]
  rfl
def f2436_state_r9_1_2_4_2_1 : CutState := ⟨13,[9220,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[162,1058]),(false,[194,578,1090]),(false,[140,2060]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_1_2_4_2_1 : frontier 4 5 f2436_state_r9_1_2_4_2_1 = [] := by decide +kernel
theorem f2436_done_r9_1_2_4_2_1 : cutEval 4 f2436_state_r9_1_2_4_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_2_4_2_1]
  rfl
end ShanDenseSearch
