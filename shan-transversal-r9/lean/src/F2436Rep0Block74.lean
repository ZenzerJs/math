import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block72
import F2436Rep0Block73
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_3_2_0 : CutState := ⟨14,[9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10248,10272]),(false,[145,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_1_3_2_0 : frontier 4 1 f2436_state_r0_1_3_2_0 = [f2436_state_r0_1_3_2_0_0, f2436_state_r0_1_3_2_0_1, f2436_state_r0_1_3_2_0_2, f2436_state_r0_1_3_2_0_3, f2436_state_r0_1_3_2_0_4] := by decide +kernel
theorem f2436_done_r0_1_3_2_0 : cutEval 4 f2436_state_r0_1_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_0]
  simp [f2436_done_r0_1_3_2_0_0, f2436_done_r0_1_3_2_0_1, f2436_done_r0_1_3_2_0_2, f2436_done_r0_1_3_2_0_3, f2436_done_r0_1_3_2_0_4]
def f2436_state_r0_1_3_2_1 : CutState := ⟨14,[9218,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148]),(false,[164,292]),(false,[196,324]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_1_3_2_1 : frontier 4 3 f2436_state_r0_1_3_2_1 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_1 : cutEval 4 f2436_state_r0_1_3_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_2_1]
  rfl
def f2436_state_r0_1_3_2_2_0 : CutState := ⟨13,[6145,9224,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,529,1041]),(false,[161,289,545,1057,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[208,592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_1_3_2_2_0 : frontier 4 2 f2436_state_r0_1_3_2_2_0 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_2_0 : cutEval 4 f2436_state_r0_1_3_2_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_3_2_2_0]
  rfl
def f2436_state_r0_1_3_2_2_1 : CutState := ⟨13,[6148,9224,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268]),(false,[148]),(false,[164,292]),(false,[196,324]),(false,[208,592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_1_3_2_2_1 : frontier 4 2 f2436_state_r0_1_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_2_1 : cutEval 4 f2436_state_r0_1_3_2_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_3_2_2_1]
  rfl
def f2436_state_r0_1_3_2_2_2 : CutState := ⟨13,[6152,9224,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[208]),(false,[352])],1,11⟩
theorem f2436_children_r0_1_3_2_2_2 : frontier 4 5 f2436_state_r0_1_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_2_2 : cutEval 4 f2436_state_r0_1_3_2_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_3_2_2_2]
  rfl
def f2436_state_r0_1_3_2_2_3 : CutState := ⟨13,[9224,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[208,592,1104]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_1_3_2_2_3 : frontier 4 1 f2436_state_r0_1_3_2_2_3 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_2_3 : cutEval 4 f2436_state_r0_1_3_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_2_3]
  rfl
def f2436_state_r0_1_3_2_2 : CutState := ⟨14,[9224,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10241,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[208,592,1104]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_1_3_2_2 : frontier 4 1 f2436_state_r0_1_3_2_2 = [f2436_state_r0_1_3_2_2_0, f2436_state_r0_1_3_2_2_1, f2436_state_r0_1_3_2_2_2, f2436_state_r0_1_3_2_2_3] := by decide +kernel
theorem f2436_done_r0_1_3_2_2 : cutEval 4 f2436_state_r0_1_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_2]
  simp [f2436_done_r0_1_3_2_2_0, f2436_done_r0_1_3_2_2_1, f2436_done_r0_1_3_2_2_2, f2436_done_r0_1_3_2_2_3]
def f2436_state_r0_1_3_2_3 : CutState := ⟨14,[9248,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[208,592,1104]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_1_3_2_3 : frontier 4 1 f2436_state_r0_1_3_2_3 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_3 : cutEval 4 f2436_state_r0_1_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_2_3]
  rfl
end ShanDenseSearch
