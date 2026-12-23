import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_4_0_3_2_0_0 : CutState := ⟨11,[145,10242,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,266,522]),(false,[274,1042]),(false,[162,546,1058,4130]),(false,[194,4162]),(false,[140,268]),(false,[276,2068,8212]),(false,[2084]),(false,[2116]),(false,[336]),(false,[224])],0,10⟩
theorem f2436_children_r2_0_4_0_3_2_0_0 : frontier 4 3 f2436_state_r2_0_4_0_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_0_0 : cutEval 4 f2436_state_r2_0_4_0_3_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_0_3_2_0_0]
  rfl
def f2436_state_r2_0_4_0_3_2_0_1 : CutState := ⟨11,[1041,10242,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,522]),(false,[146,274]),(false,[162,546,1058,4130]),(false,[4162]),(false,[140,268,524]),(false,[276,2068,8212]),(false,[2084]),(false,[2116]),(false,[336]),(false,[224])],0,10⟩
theorem f2436_children_r2_0_4_0_3_2_0_1 : frontier 4 3 f2436_state_r2_0_4_0_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_0_1 : cutEval 4 f2436_state_r2_0_4_0_3_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_0_3_2_0_1]
  rfl
def f2436_state_r2_0_4_0_3_2_0_2 : CutState := ⟨11,[8209,10242,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042]),(false,[162,546,4130]),(false,[194,4162]),(false,[140,268,524]),(false,[276,2068]),(false,[2084]),(false,[2116]),(false,[336]),(false,[224])],0,10⟩
theorem f2436_children_r2_0_4_0_3_2_0_2 : frontier 4 4 f2436_state_r2_0_4_0_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_0_2 : cutEval 4 f2436_state_r2_0_4_0_3_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_4_0_3_2_0_2]
  rfl
def f2436_state_r2_0_4_0_3_2_0_3 : CutState := ⟨11,[10242,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042]),(false,[162,546,1058,4130]),(false,[194,4162]),(false,[140,268,524]),(false,[276,2068,8212]),(false,[2084]),(false,[2116]),(false,[336]),(false,[224])],0,11⟩
theorem f2436_children_r2_0_4_0_3_2_0_3 : frontier 4 3 f2436_state_r2_0_4_0_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_0_3 : cutEval 4 f2436_state_r2_0_4_0_3_2_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_0_3_2_0_3]
  rfl
def f2436_state_r2_0_4_0_3_2_0 : CutState := ⟨12,[10242,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042]),(false,[162,546,1058,4130]),(false,[194,4162]),(false,[140,268,524]),(false,[276,2068,8212]),(false,[2084]),(false,[2116]),(false,[336]),(false,[224])],0,11⟩
theorem f2436_children_r2_0_4_0_3_2_0 : frontier 4 1 f2436_state_r2_0_4_0_3_2_0 = [f2436_state_r2_0_4_0_3_2_0_0, f2436_state_r2_0_4_0_3_2_0_1, f2436_state_r2_0_4_0_3_2_0_2, f2436_state_r2_0_4_0_3_2_0_3] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_0 : cutEval 4 f2436_state_r2_0_4_0_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_3_2_0]
  simp [f2436_done_r2_0_4_0_3_2_0_0, f2436_done_r2_0_4_0_3_2_0_1, f2436_done_r2_0_4_0_3_2_0_2, f2436_done_r2_0_4_0_3_2_0_3]
def f2436_state_r2_0_4_0_3_2_1_0 : CutState := ⟨11,[145,10244,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,266]),(false,[274,2066,8210]),(false,[2082]),(false,[2114]),(false,[140,268,524]),(false,[276,1044]),(false,[164,548,1060,4132]),(false,[196,4164]),(false,[336]),(false,[224])],0,10⟩
theorem f2436_children_r2_0_4_0_3_2_1_0 : frontier 4 4 f2436_state_r2_0_4_0_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_1_0 : cutEval 4 f2436_state_r2_0_4_0_3_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_4_0_3_2_1_0]
  rfl
def f2436_state_r2_0_4_0_3_2_1_1 : CutState := ⟨11,[1041,10244,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,522]),(false,[274,2066,8210]),(false,[2082]),(false,[2114]),(false,[140,268,524]),(false,[148,276]),(false,[164,548,1060,4132]),(false,[4164]),(false,[336]),(false,[224])],0,10⟩
theorem f2436_children_r2_0_4_0_3_2_1_1 : frontier 4 3 f2436_state_r2_0_4_0_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_1_1 : cutEval 4 f2436_state_r2_0_4_0_3_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_0_3_2_1_1]
  rfl
def f2436_state_r2_0_4_0_3_2_1_2 : CutState := ⟨11,[8209,10244,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,522]),(false,[274,2066]),(false,[2082]),(false,[2114]),(false,[140,268,524]),(false,[148,276,1044]),(false,[164,548,4132]),(false,[196,4164]),(false,[336]),(false,[224])],0,10⟩
theorem f2436_children_r2_0_4_0_3_2_1_2 : frontier 4 4 f2436_state_r2_0_4_0_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_1_2 : cutEval 4 f2436_state_r2_0_4_0_3_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_4_0_3_2_1_2]
  rfl
end ShanDenseSearch
