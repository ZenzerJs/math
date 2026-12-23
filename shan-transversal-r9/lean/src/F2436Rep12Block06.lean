import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block05
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_0 : CutState := ⟨15,[2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_0_2_0 : frontier 4 1 f2436_state_r12_0_2_0 = [f2436_state_r12_0_2_0_0, f2436_state_r12_0_2_0_1, f2436_state_r12_0_2_0_2, f2436_state_r12_0_2_0_3] := by decide +kernel
theorem f2436_done_r12_0_2_0 : cutEval 4 f2436_state_r12_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0]
  simp [f2436_done_r12_0_2_0_0, f2436_done_r12_0_2_0_1, f2436_done_r12_0_2_0_2, f2436_done_r12_0_2_0_3]
def f2436_state_r12_0_2_1_0_0 : CutState := ⟨13,[6146,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530]),(false,[546]),(false,[]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r12_0_2_1_0_0 : frontier 4 2 f2436_state_r12_0_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_0 : cutEval 4 f2436_state_r12_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_0_2_1_0_0]
  rfl
def f2436_state_r12_0_2_1_0_1_0 : CutState := ⟨12,[10242,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[546,4130]),(false,[4162]),(false,[140,1036]),(false,[276,8212]),(false,[292,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r12_0_2_1_0_1_0 : frontier 4 3 f2436_state_r12_0_2_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_0 : cutEval 4 f2436_state_r12_0_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_1_0_1_0]
  rfl
def f2436_state_r12_0_2_1_0_1_1_0 : CutState := ⟨11,[145,10256,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[276,1044,4116]),(false,[292,8228]),(false,[196,4164]),(false,[336]),(false,[352,2144])],0,10⟩
theorem f2436_children_r12_0_2_1_0_1_1_0 : frontier 4 4 f2436_state_r12_0_2_1_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_1_0 : cutEval 4 f2436_state_r12_0_2_1_0_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_1_0]
  rfl
def f2436_state_r12_0_2_1_0_1_1_1 : CutState := ⟨11,[1041,10256,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,276,4116]),(false,[292]),(false,[196,4164]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_1_0_1_1_1 : frontier 4 4 f2436_state_r12_0_2_1_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_1_1 : cutEval 4 f2436_state_r12_0_2_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_1_1]
  rfl
def f2436_state_r12_0_2_1_0_1_1_2 : CutState := ⟨11,[10256,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116]),(false,[292,8228]),(false,[196,4164]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r12_0_2_1_0_1_1_2 : frontier 4 4 f2436_state_r12_0_2_1_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_1_2 : cutEval 4 f2436_state_r12_0_2_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_1_2]
  rfl
def f2436_state_r12_0_2_1_0_1_1 : CutState := ⟨12,[10256,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116]),(false,[292,8228]),(false,[196,4164]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r12_0_2_1_0_1_1 : frontier 4 1 f2436_state_r12_0_2_1_0_1_1 = [f2436_state_r12_0_2_1_0_1_1_0, f2436_state_r12_0_2_1_0_1_1_1, f2436_state_r12_0_2_1_0_1_1_2] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_1 : cutEval 4 f2436_state_r12_0_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_0_1_1]
  simp [f2436_done_r12_0_2_1_0_1_1_0, f2436_done_r12_0_2_1_0_1_1_1, f2436_done_r12_0_2_1_0_1_1_2]
def f2436_state_r12_0_2_1_0_1_2_0 : CutState := ⟨11,[145,10272,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,1034]),(false,[2066]),(false,[546]),(false,[2114]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_0_2_1_0_1_2_0 : frontier 4 4 f2436_state_r12_0_2_1_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_2_0 : cutEval 4 f2436_state_r12_0_2_1_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_2_0]
  rfl
end ShanDenseSearch
