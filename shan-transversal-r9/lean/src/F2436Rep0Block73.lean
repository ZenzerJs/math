import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block72
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_3_2_0_3_0_1 : CutState := ⟨11,[529,10248,6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,4106]),(false,[]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,4108]),(false,[148,2068,4116]),(false,[292]),(false,[324]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_1_3_2_0_3_0_1 : frontier 4 2 f2436_state_r0_1_3_2_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_0_1 : cutEval 4 f2436_state_r0_1_3_2_0_3_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_3_2_0_3_0_1]
  rfl
def f2436_state_r0_1_3_2_0_3_0_2 : CutState := ⟨11,[2065,10248,6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[522,1034,4106]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,4116]),(false,[164,292]),(false,[324]),(false,[]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_1_3_2_0_3_0_2 : frontier 4 3 f2436_state_r0_1_3_2_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_0_2 : cutEval 4 f2436_state_r0_1_3_2_0_3_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_2_0_3_0_2]
  rfl
def f2436_state_r0_1_3_2_0_3_0_3 : CutState := ⟨11,[4113,10248,6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530]),(false,[8226]),(false,[578,8258]),(false,[140,268,1036,4108]),(false,[148,2068]),(false,[164,292]),(false,[324]),(false,[2128]),(false,[8288])],0,10⟩
theorem f2436_children_r0_1_3_2_0_3_0_3 : frontier 4 4 f2436_state_r0_1_3_2_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_0_3 : cutEval 4 f2436_state_r0_1_3_2_0_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_3_2_0_3_0_3]
  rfl
def f2436_state_r0_1_3_2_0_3_0_4 : CutState := ⟨11,[10248,6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_1_3_2_0_3_0_4 : frontier 4 3 f2436_state_r0_1_3_2_0_3_0_4 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_0_4 : cutEval 4 f2436_state_r0_1_3_2_0_3_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_2_0_3_0_4]
  rfl
def f2436_state_r0_1_3_2_0_3_0 : CutState := ⟨12,[10248,6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_1_3_2_0_3_0 : frontier 4 1 f2436_state_r0_1_3_2_0_3_0 = [f2436_state_r0_1_3_2_0_3_0_0, f2436_state_r0_1_3_2_0_3_0_1, f2436_state_r0_1_3_2_0_3_0_2, f2436_state_r0_1_3_2_0_3_0_3, f2436_state_r0_1_3_2_0_3_0_4] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_0 : cutEval 4 f2436_state_r0_1_3_2_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_0_3_0]
  simp [f2436_done_r0_1_3_2_0_3_0_0, f2436_done_r0_1_3_2_0_3_0_1, f2436_done_r0_1_3_2_0_3_0_2, f2436_done_r0_1_3_2_0_3_0_3, f2436_done_r0_1_3_2_0_3_0_4]
def f2436_state_r0_1_3_2_0_3_1 : CutState := ⟨12,[6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_1_3_2_0_3_1 : frontier 4 1 f2436_state_r0_1_3_2_0_3_1 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_1 : cutEval 4 f2436_state_r0_1_3_2_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_0_3_1]
  rfl
def f2436_state_r0_1_3_2_0_3 : CutState := ⟨13,[6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,529,2065,4113]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[324]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_1_3_2_0_3 : frontier 4 1 f2436_state_r0_1_3_2_0_3 = [f2436_state_r0_1_3_2_0_3_0, f2436_state_r0_1_3_2_0_3_1] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3 : cutEval 4 f2436_state_r0_1_3_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_0_3]
  simp [f2436_done_r0_1_3_2_0_3_0, f2436_done_r0_1_3_2_0_3_1]
def f2436_state_r0_1_3_2_0_4 : CutState := ⟨13,[9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_1_3_2_0_4 : frontier 4 1 f2436_state_r0_1_3_2_0_4 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_4 : cutEval 4 f2436_state_r0_1_3_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_0_4]
  rfl
end ShanDenseSearch
