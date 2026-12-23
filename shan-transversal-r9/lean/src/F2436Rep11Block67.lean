import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_2_0_1_1 : CutState := ⟨12,[9218,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_2_0_1_1 : frontier 4 4 f2436_state_r11_1_2_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_1 : cutEval 4 f2436_state_r11_1_2_2_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_2_0_1_1]
  rfl
def f2436_state_r11_1_2_2_0_1_2 : CutState := ⟨12,[9232,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[530]),(false,[546,1058,8226]),(false,[578,1090]),(false,[1036,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r11_1_2_2_0_1_2 : frontier 4 5 f2436_state_r11_1_2_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_2 : cutEval 4 f2436_state_r11_1_2_2_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_2_2_0_1_2]
  rfl
def f2436_state_r11_1_2_2_0_1_3_0 : CutState := ⟨11,[145,9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,2081]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116]),(false,[]),(false,[])],0,10⟩
theorem f2436_children_r11_1_2_2_0_1_3_0 : frontier 4 1 f2436_state_r11_1_2_2_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3_0 : cutEval 4 f2436_state_r11_1_2_2_0_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_1_3_0]
  rfl
def f2436_state_r11_1_2_2_0_1_3_1 : CutState := ⟨11,[273,9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546]),(false,[578]),(false,[1036,4108]),(false,[]),(false,[164,292,2084,4132]),(false,[2116]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_2_0_1_3_1 : frontier 4 1 f2436_state_r11_1_2_2_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3_1 : cutEval 4 f2436_state_r11_1_2_2_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_1_3_1]
  rfl
def f2436_state_r11_1_2_2_0_1_3_2 : CutState := ⟨11,[1041,9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,1034,4106]),(false,[530,8210]),(false,[546]),(false,[578,1090]),(false,[1036,4108]),(false,[276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_2_0_1_3_2 : frontier 4 4 f2436_state_r11_1_2_2_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3_2 : cutEval 4 f2436_state_r11_1_2_2_0_1_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_2_0_1_3_2]
  rfl
def f2436_state_r11_1_2_2_0_1_3_3 : CutState := ⟨11,[2065,9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[1034]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_2_0_1_3_3 : frontier 4 3 f2436_state_r11_1_2_2_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3_3 : cutEval 4 f2436_state_r11_1_2_2_0_1_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_2_0_1_3_3]
  rfl
def f2436_state_r11_1_2_2_0_1_3_4 : CutState := ⟨11,[8209,9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,1034,4106]),(false,[530,1042]),(false,[546]),(false,[578,1090]),(false,[1036,4108]),(false,[276]),(false,[292,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_2_0_1_3_4 : frontier 4 3 f2436_state_r11_1_2_2_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3_4 : cutEval 4 f2436_state_r11_1_2_2_0_1_3_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_2_0_1_3_4]
  rfl
def f2436_state_r11_1_2_2_0_1_3_5 : CutState := ⟨11,[9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_2_0_1_3_5 : frontier 4 1 f2436_state_r11_1_2_2_0_1_3_5 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3_5 : cutEval 4 f2436_state_r11_1_2_2_0_1_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_1_3_5]
  rfl
end ShanDenseSearch
