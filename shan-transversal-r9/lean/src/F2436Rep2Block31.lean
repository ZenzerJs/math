import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block30
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_1_1 : CutState := ⟨15,[4616,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,2060]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_1_1_1 : frontier 4 4 f2436_state_r2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r2_1_1_1 : cutEval 4 f2436_state_r2_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_1_1_1]
  rfl
def f2436_state_r2_1_1_2 : CutState := ⟨15,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r2_1_1_2 : frontier 4 1 f2436_state_r2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r2_1_1_2 : cutEval 4 f2436_state_r2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_1_2]
  rfl
def f2436_state_r2_1_1 : CutState := ⟨16,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r2_1_1 : frontier 4 1 f2436_state_r2_1_1 = [f2436_state_r2_1_1_0, f2436_state_r2_1_1_1, f2436_state_r2_1_1_2] := by decide +kernel
theorem f2436_done_r2_1_1 : cutEval 4 f2436_state_r2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_1]
  simp [f2436_done_r2_1_1_0, f2436_done_r2_1_1_1, f2436_done_r2_1_1_2]
def f2436_state_r2_1_2_0_0_0_0 : CutState := ⟨12,[10244,6152,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034]),(false,[8210]),(false,[8226]),(false,[]),(false,[140,524,1036]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_1_2_0_0_0_0 : frontier 4 1 f2436_state_r2_1_2_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_0_0 : cutEval 4 f2436_state_r2_1_2_0_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_0_0_0_0]
  rfl
def f2436_state_r2_1_2_0_0_0_1 : CutState := ⟨12,[10256,6152,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289,2081]),(false,[138,522,1034]),(false,[146,530,1042,4114]),(false,[8226]),(false,[194,578,1090]),(false,[140,524,1036]),(false,[148,276,4116]),(false,[292,2084,8228]),(false,[]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_1_2_0_0_0_1 : frontier 4 5 f2436_state_r2_1_2_0_0_0_1 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_0_1 : cutEval 4 f2436_state_r2_1_2_0_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_1_2_0_0_0_1]
  rfl
def f2436_state_r2_1_2_0_0_0_2 : CutState := ⟨12,[10272,6152,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289]),(false,[138,522,1034]),(false,[8210]),(false,[162,546,1058,4130]),(false,[194,578,1090]),(false,[140,524,1036]),(false,[276,2068,8212]),(false,[164,292,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_1_2_0_0_0_2 : frontier 4 5 f2436_state_r2_1_2_0_0_0_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_0_2 : cutEval 4 f2436_state_r2_1_2_0_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_1_2_0_0_0_2]
  rfl
def f2436_state_r2_1_2_0_0_0_3 : CutState := ⟨12,[6152,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090]),(false,[140,524,1036]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_0_0_0_3 : frontier 4 1 f2436_state_r2_1_2_0_0_0_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_0_3 : cutEval 4 f2436_state_r2_1_2_0_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_0_0_0_3]
  rfl
def f2436_state_r2_1_2_0_0_0 : CutState := ⟨13,[6152,9217,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090]),(false,[140,524,1036]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_0_0_0 : frontier 4 1 f2436_state_r2_1_2_0_0_0 = [f2436_state_r2_1_2_0_0_0_0, f2436_state_r2_1_2_0_0_0_1, f2436_state_r2_1_2_0_0_0_2, f2436_state_r2_1_2_0_0_0_3] := by decide +kernel
theorem f2436_done_r2_1_2_0_0_0 : cutEval 4 f2436_state_r2_1_2_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_0_0_0]
  simp [f2436_done_r2_1_2_0_0_0_0, f2436_done_r2_1_2_0_0_0_1, f2436_done_r2_1_2_0_0_0_2, f2436_done_r2_1_2_0_0_0_3]
end ShanDenseSearch
