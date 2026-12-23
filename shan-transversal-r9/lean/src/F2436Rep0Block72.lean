import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block71
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_3_1_2 : CutState := ⟨14,[9224,8706,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,2060,4108]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_1_3_1_2 : frontier 4 3 f2436_state_r0_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_3_1_2 : cutEval 4 f2436_state_r0_1_3_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_1_2]
  rfl
def f2436_state_r0_1_3_1_3 : CutState := ⟨14,[9248,8706,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[8260]),(false,[208,592,1104]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_1_3_1_3 : frontier 4 1 f2436_state_r0_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r0_1_3_1_3 : cutEval 4 f2436_state_r0_1_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_1_3]
  rfl
def f2436_state_r0_1_3_1_4 : CutState := ⟨14,[8706,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_1_3_1_4 : frontier 4 1 f2436_state_r0_1_3_1_4 = [] := by decide +kernel
theorem f2436_done_r0_1_3_1_4 : cutEval 4 f2436_state_r0_1_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_1_4]
  rfl
def f2436_state_r0_1_3_1 : CutState := ⟨15,[8706,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_1_3_1 : frontier 4 1 f2436_state_r0_1_3_1 = [f2436_state_r0_1_3_1_0, f2436_state_r0_1_3_1_1, f2436_state_r0_1_3_1_2, f2436_state_r0_1_3_1_3, f2436_state_r0_1_3_1_4] := by decide +kernel
theorem f2436_done_r0_1_3_1 : cutEval 4 f2436_state_r0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_1]
  simp [f2436_done_r0_1_3_1_0, f2436_done_r0_1_3_1_1, f2436_done_r0_1_3_1_2, f2436_done_r0_1_3_1_3, f2436_done_r0_1_3_1_4]
def f2436_state_r0_1_3_2_0_0 : CutState := ⟨13,[6145,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r0_1_3_2_0_0 : frontier 4 5 f2436_state_r0_1_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_0 : cutEval 4 f2436_state_r0_1_3_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_3_2_0_0]
  rfl
def f2436_state_r0_1_3_2_0_1 : CutState := ⟨13,[6152,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[324]),(false,[208,592,2128,4176]),(false,[352,2144])],1,11⟩
theorem f2436_children_r0_1_3_2_0_1 : frontier 4 4 f2436_state_r0_1_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_1 : cutEval 4 f2436_state_r0_1_3_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_3_2_0_1]
  rfl
def f2436_state_r0_1_3_2_0_2 : CutState := ⟨13,[6160,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148]),(false,[164,292,2084]),(false,[324]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_1_3_2_0_2 : frontier 4 2 f2436_state_r0_1_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_2 : cutEval 4 f2436_state_r0_1_3_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_1_3_2_0_2]
  rfl
def f2436_state_r0_1_3_2_0_3_0_0 : CutState := ⟨11,[145,10248,6176,9217,8708,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,545]),(false,[138,522,4106]),(false,[530]),(false,[8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_1_3_2_0_3_0_0 : frontier 4 3 f2436_state_r0_1_3_2_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r0_1_3_2_0_3_0_0 : cutEval 4 f2436_state_r0_1_3_2_0_3_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_2_0_3_0_0]
  rfl
end ShanDenseSearch
