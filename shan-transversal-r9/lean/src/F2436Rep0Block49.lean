import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_4_3_0_0 : CutState := ⟨13,[6152,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_3_0_0 : frontier 4 5 f2436_state_r0_0_4_3_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_0 : cutEval 4 f2436_state_r0_0_4_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_4_3_0_0]
  rfl
def f2436_state_r0_0_4_3_0_1_0 : CutState := ⟨12,[10242,6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[162,546,4130]),(false,[194,322]),(false,[140,268,1036,2060,4108]),(false,[276,8212]),(false,[2084]),(false,[324,8260]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r0_0_4_3_0_1_0 : frontier 4 5 f2436_state_r0_0_4_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1_0 : cutEval 4 f2436_state_r0_0_4_3_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_4_3_0_1_0]
  rfl
def f2436_state_r0_0_4_3_0_1_1_0 : CutState := ⟨11,[145,10244,6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,266,1034,2058,4106]),(false,[274,8210]),(false,[]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[276,1044]),(false,[164,548,4132]),(false,[196,324]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r0_0_4_3_0_1_1_0 : frontier 4 1 f2436_state_r0_0_4_3_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1_1_0 : cutEval 4 f2436_state_r0_0_4_3_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_0_1_1_0]
  rfl
def f2436_state_r0_0_4_3_0_1_1_1 : CutState := ⟨11,[529,10244,6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[266,1034,2058]),(false,[274,8210]),(false,[2082]),(false,[322,8258]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[164,548,4132]),(false,[196,324]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r0_0_4_3_0_1_1_1 : frontier 4 4 f2436_state_r0_0_4_3_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1_1_1 : cutEval 4 f2436_state_r0_0_4_3_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_3_0_1_1_1]
  rfl
def f2436_state_r0_0_4_3_0_1_1_2 : CutState := ⟨11,[10244,6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[274,8210]),(false,[2082]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[148,276,1044]),(false,[164,548,4132]),(false,[196,324]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r0_0_4_3_0_1_1_2 : frontier 4 4 f2436_state_r0_0_4_3_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1_1_2 : cutEval 4 f2436_state_r0_0_4_3_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_3_0_1_1_2]
  rfl
def f2436_state_r0_0_4_3_0_1_1 : CutState := ⟨12,[10244,6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[274,8210]),(false,[2082]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[148,276,1044]),(false,[164,548,4132]),(false,[196,324]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r0_0_4_3_0_1_1 : frontier 4 1 f2436_state_r0_0_4_3_0_1_1 = [f2436_state_r0_0_4_3_0_1_1_0, f2436_state_r0_0_4_3_0_1_1_1, f2436_state_r0_0_4_3_0_1_1_2] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1_1 : cutEval 4 f2436_state_r0_0_4_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_0_1_1]
  simp [f2436_done_r0_0_4_3_0_1_1_0, f2436_done_r0_0_4_3_0_1_1_1, f2436_done_r0_0_4_3_0_1_1_2]
def f2436_state_r0_0_4_3_0_1_2 : CutState := ⟨12,[6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[162,546,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[164,548,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_3_0_1_2 : frontier 4 1 f2436_state_r0_0_4_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1_2 : cutEval 4 f2436_state_r0_0_4_3_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_0_1_2]
  rfl
def f2436_state_r0_0_4_3_0_1 : CutState := ⟨13,[6160,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[162,546,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[164,548,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_3_0_1 : frontier 4 1 f2436_state_r0_0_4_3_0_1 = [f2436_state_r0_0_4_3_0_1_0, f2436_state_r0_0_4_3_0_1_1, f2436_state_r0_0_4_3_0_1_2] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_1 : cutEval 4 f2436_state_r0_0_4_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_0_1]
  simp [f2436_done_r0_0_4_3_0_1_0, f2436_done_r0_0_4_3_0_1_1, f2436_done_r0_0_4_3_0_1_2]
end ShanDenseSearch
