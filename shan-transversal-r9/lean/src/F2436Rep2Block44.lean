import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_3_0_0 : CutState := ⟨14,[9217,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_3_0_0 : frontier 4 7 f2436_state_r2_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r2_1_3_0_0 : cutEval 4 f2436_state_r2_1_3_0_0 = false := by
  rw [← frontier_correct 4 7, f2436_children_r2_1_3_0_0]
  rfl
def f2436_state_r2_1_3_0_1 : CutState := ⟨14,[9218,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[146,530,4114]),(false,[162]),(false,[194,578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148]),(false,[164,292,8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_3_0_1 : frontier 4 3 f2436_state_r2_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r2_1_3_0_1 : cutEval 4 f2436_state_r2_1_3_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_3_0_1]
  rfl
def f2436_state_r2_1_3_0_2 : CutState := ⟨14,[9224,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10241,10244,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,2060,4108]),(false,[2068,4116]),(false,[292,2084,8228]),(false,[2116,4164]),(false,[592,1104]),(false,[352,1120,8288])],2,11⟩
theorem f2436_children_r2_1_3_0_2 : frontier 4 3 f2436_state_r2_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_3_0_2 : cutEval 4 f2436_state_r2_1_3_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_3_0_2]
  rfl
def f2436_state_r2_1_3_0_3 : CutState := ⟨14,[9248,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042]),(false,[162]),(false,[194,578,1090,4162]),(false,[268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r2_1_3_0_3 : frontier 4 2 f2436_state_r2_1_3_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_3_0_3 : cutEval 4 f2436_state_r2_1_3_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_1_3_0_3]
  rfl
def f2436_state_r2_1_3_0_4 : CutState := ⟨14,[4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_1_3_0_4 : frontier 4 1 f2436_state_r2_1_3_0_4 = [] := by decide +kernel
theorem f2436_done_r2_1_3_0_4 : cutEval 4 f2436_state_r2_1_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_3_0_4]
  rfl
def f2436_state_r2_1_3_0 : CutState := ⟨15,[4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_1_3_0 : frontier 4 1 f2436_state_r2_1_3_0 = [f2436_state_r2_1_3_0_0, f2436_state_r2_1_3_0_1, f2436_state_r2_1_3_0_2, f2436_state_r2_1_3_0_3, f2436_state_r2_1_3_0_4] := by decide +kernel
theorem f2436_done_r2_1_3_0 : cutEval 4 f2436_state_r2_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_3_0]
  simp [f2436_done_r2_1_3_0_0, f2436_done_r2_1_3_0_1, f2436_done_r2_1_3_0_2, f2436_done_r2_1_3_0_3, f2436_done_r2_1_3_0_4]
def f2436_state_r2_1_3_1 : CutState := ⟨15,[4624,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],3,11⟩
theorem f2436_children_r2_1_3_1 : frontier 4 4 f2436_state_r2_1_3_1 = [] := by decide +kernel
theorem f2436_done_r2_1_3_1 : cutEval 4 f2436_state_r2_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_1_3_1]
  rfl
def f2436_state_r2_1_3_2 : CutState := ⟨15,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r2_1_3_2 : frontier 4 1 f2436_state_r2_1_3_2 = [] := by decide +kernel
theorem f2436_done_r2_1_3_2 : cutEval 4 f2436_state_r2_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_3_2]
  rfl
end ShanDenseSearch
