import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_3_2_0_1_0 : CutState := ⟨12,[9217,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,2065]),(false,[161,289,2081]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[592,2128,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_3_2_0_1_0 : frontier 4 4 f2436_state_r11_1_3_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_0 : cutEval 4 f2436_state_r11_1_3_2_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_3_2_0_1_0]
  rfl
def f2436_state_r11_1_3_2_0_1_1 : CutState := ⟨12,[9218,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,4108]),(false,[148]),(false,[164,292]),(false,[]),(false,[592,2128,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_3_2_0_1_1 : frontier 4 1 f2436_state_r11_1_3_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_1 : cutEval 4 f2436_state_r11_1_3_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_2_0_1_1]
  rfl
def f2436_state_r11_1_3_2_0_1_2_0 : CutState := ⟨11,[145,9224,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042]),(false,[1058]),(false,[578,1090]),(false,[140,268,4108]),(false,[2068,4116]),(false,[292,2084]),(false,[2116]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r11_1_3_2_0_1_2_0 : frontier 4 4 f2436_state_r11_1_3_2_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_2_0 : cutEval 4 f2436_state_r11_1_3_2_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_3_2_0_1_2_0]
  rfl
def f2436_state_r11_1_3_2_0_1_2_1 : CutState := ⟨11,[1041,9224,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,8225]),(false,[138,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,4108]),(false,[2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r11_1_3_2_0_1_2_1 : frontier 4 3 f2436_state_r11_1_3_2_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_2_1 : cutEval 4 f2436_state_r11_1_3_2_0_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_3_2_0_1_2_1]
  rfl
def f2436_state_r11_1_3_2_0_1_2_2 : CutState := ⟨11,[2065,9224,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,4108]),(false,[4116]),(false,[292,2084]),(false,[2116]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r11_1_3_2_0_1_2_2 : frontier 4 3 f2436_state_r11_1_3_2_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_2_2 : cutEval 4 f2436_state_r11_1_3_2_0_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_3_2_0_1_2_2]
  rfl
def f2436_state_r11_1_3_2_0_1_2_3 : CutState := ⟨11,[9224,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,4108]),(false,[2068,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r11_1_3_2_0_1_2_3 : frontier 4 1 f2436_state_r11_1_3_2_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_2_3 : cutEval 4 f2436_state_r11_1_3_2_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_2_0_1_2_3]
  rfl
def f2436_state_r11_1_3_2_0_1_2 : CutState := ⟨12,[9224,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,4108]),(false,[2068,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r11_1_3_2_0_1_2 : frontier 4 1 f2436_state_r11_1_3_2_0_1_2 = [f2436_state_r11_1_3_2_0_1_2_0, f2436_state_r11_1_3_2_0_1_2_1, f2436_state_r11_1_3_2_0_1_2_2, f2436_state_r11_1_3_2_0_1_2_3] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_2 : cutEval 4 f2436_state_r11_1_3_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_2_0_1_2]
  simp [f2436_done_r11_1_3_2_0_1_2_0, f2436_done_r11_1_3_2_0_1_2_1, f2436_done_r11_1_3_2_0_1_2_2, f2436_done_r11_1_3_2_0_1_2_3]
def f2436_state_r11_1_3_2_0_1_3 : CutState := ⟨12,[9248,8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,2081]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[578,1090]),(false,[268,1036,4108]),(false,[]),(false,[164,292,2084]),(false,[2116,4164]),(false,[592]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_3_2_0_1_3 : frontier 4 1 f2436_state_r11_1_3_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_3_2_0_1_3 : cutEval 4 f2436_state_r11_1_3_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_3_2_0_1_3]
  rfl
end ShanDenseSearch
