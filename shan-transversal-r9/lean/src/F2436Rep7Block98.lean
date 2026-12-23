import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_3_2_1 : CutState := ⟨14,[8706,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_1_3_2_1 : frontier 4 3 f2436_state_r7_1_3_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_1 : cutEval 4 f2436_state_r7_1_3_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_3_2_1]
  rfl
def f2436_state_r7_1_3_2_2_0_0 : CutState := ⟨12,[6145,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[592,2128,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_3_2_2_0_0 : frontier 4 3 f2436_state_r7_1_3_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_0 : cutEval 4 f2436_state_r7_1_3_2_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_3_2_2_0_0]
  rfl
def f2436_state_r7_1_3_2_2_0_1 : CutState := ⟨12,[6160,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148]),(false,[164,292,2084]),(false,[324]),(false,[592]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_3_2_2_0_1 : frontier 4 2 f2436_state_r7_1_3_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_1 : cutEval 4 f2436_state_r7_1_3_2_2_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_1_3_2_2_0_1]
  rfl
def f2436_state_r7_1_3_2_2_0_2_0 : CutState := ⟨11,[145,6176,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,545]),(false,[138,4106,8202]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[])],0,10⟩
theorem f2436_children_r7_1_3_2_2_0_2_0 : frontier 4 1 f2436_state_r7_1_3_2_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_2_0 : cutEval 4 f2436_state_r7_1_3_2_2_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_0_2_0]
  rfl
def f2436_state_r7_1_3_2_2_0_2_1 : CutState := ⟨11,[529,6176,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,1034,4106,8202]),(false,[]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[2128,4176]),(false,[])],0,10⟩
theorem f2436_children_r7_1_3_2_2_0_2_1 : frontier 4 1 f2436_state_r7_1_3_2_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_2_1 : cutEval 4 f2436_state_r7_1_3_2_2_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_0_2_1]
  rfl
def f2436_state_r7_1_3_2_2_0_2_2 : CutState := ⟨11,[2065,6176,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,4116]),(false,[164,292]),(false,[324]),(false,[592,4176]),(false,[])],0,10⟩
theorem f2436_children_r7_1_3_2_2_0_2_2 : frontier 4 4 f2436_state_r7_1_3_2_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_2_2 : cutEval 4 f2436_state_r7_1_3_2_2_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_3_2_2_0_2_2]
  rfl
def f2436_state_r7_1_3_2_2_0_2_3 : CutState := ⟨11,[4113,6176,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068]),(false,[164,292]),(false,[324]),(false,[592,2128]),(false,[])],0,10⟩
theorem f2436_children_r7_1_3_2_2_0_2_3 : frontier 4 4 f2436_state_r7_1_3_2_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_2_3 : cutEval 4 f2436_state_r7_1_3_2_2_0_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_3_2_2_0_2_3]
  rfl
def f2436_state_r7_1_3_2_2_0_2_4 : CutState := ⟨11,[6176,9217,8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[])],0,11⟩
theorem f2436_children_r7_1_3_2_2_0_2_4 : frontier 4 1 f2436_state_r7_1_3_2_2_0_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_3_2_2_0_2_4 : cutEval 4 f2436_state_r7_1_3_2_2_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_2_2_0_2_4]
  rfl
end ShanDenseSearch
