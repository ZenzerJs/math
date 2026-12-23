import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block123
import F2436Rep8Block124
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_2_3_4 : CutState := ⟨14,[4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_2_3_4 : frontier 4 1 f2436_state_r8_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r8_1_2_3_4 : cutEval 4 f2436_state_r8_1_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3_4]
  rfl
def f2436_state_r8_1_2_3 : CutState := ⟨15,[4624,2568,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9224,9232]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_2_3 : frontier 4 1 f2436_state_r8_1_2_3 = [f2436_state_r8_1_2_3_0, f2436_state_r8_1_2_3_1, f2436_state_r8_1_2_3_2, f2436_state_r8_1_2_3_3, f2436_state_r8_1_2_3_4] := by decide +kernel
theorem f2436_done_r8_1_2_3 : cutEval 4 f2436_state_r8_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_3]
  simp [f2436_done_r8_1_2_3_0, f2436_done_r8_1_2_3_1, f2436_done_r8_1_2_3_2, f2436_done_r8_1_2_3_3, f2436_done_r8_1_2_3_4]
def f2436_state_r8_1_2_4_0 : CutState := ⟨14,[8705,4640,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r8_1_2_4_0 : frontier 4 4 f2436_state_r8_1_2_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_2_4_0 : cutEval 4 f2436_state_r8_1_2_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_2_4_0]
  rfl
def f2436_state_r8_1_2_4_1 : CutState := ⟨14,[8706,4640,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r8_1_2_4_1 : frontier 4 3 f2436_state_r8_1_2_4_1 = [] := by decide +kernel
theorem f2436_done_r8_1_2_4_1 : cutEval 4 f2436_state_r8_1_2_4_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_2_4_1]
  rfl
def f2436_state_r8_1_2_4_2_0_0_0 : CutState := ⟨11,[145,10256,9217,8708,4640,2568,2306,7,56,73,896,3200,12416,5376],[(false,[289,2081]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[578,1090]),(false,[268,4108]),(false,[4116]),(false,[292,2084]),(false,[324]),(false,[592,4176]),(false,[])],0,10⟩
theorem f2436_children_r8_1_2_4_2_0_0_0 : frontier 4 1 f2436_state_r8_1_2_4_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r8_1_2_4_2_0_0_0 : cutEval 4 f2436_state_r8_1_2_4_2_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_4_2_0_0_0]
  rfl
def f2436_state_r8_1_2_4_2_0_0_1 : CutState := ⟨11,[273,10256,9217,8708,4640,2568,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,1034]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[268,1036,4108]),(false,[4116]),(false,[292,2084]),(false,[324]),(false,[592,4176]),(false,[2144])],0,10⟩
theorem f2436_children_r8_1_2_4_2_0_0_1 : frontier 4 3 f2436_state_r8_1_2_4_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r8_1_2_4_2_0_0_1 : cutEval 4 f2436_state_r8_1_2_4_2_0_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_2_4_2_0_0_1]
  rfl
def f2436_state_r8_1_2_4_2_0_0_2 : CutState := ⟨11,[529,10256,9217,8708,4640,2568,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,1034,4106,8202]),(false,[1042]),(false,[8226]),(false,[578,1090,8258]),(false,[268,4108]),(false,[4116]),(false,[292,2084]),(false,[324]),(false,[4176]),(false,[2144])],0,10⟩
theorem f2436_children_r8_1_2_4_2_0_0_2 : frontier 4 3 f2436_state_r8_1_2_4_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_2_4_2_0_0_2 : cutEval 4 f2436_state_r8_1_2_4_2_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_2_4_2_0_0_2]
  rfl
def f2436_state_r8_1_2_4_2_0_0_3 : CutState := ⟨11,[4113,10256,9217,8708,4640,2568,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[578,1090,8258]),(false,[268,1036,4108]),(false,[]),(false,[292,2084]),(false,[324]),(false,[592]),(false,[2144])],0,10⟩
theorem f2436_children_r8_1_2_4_2_0_0_3 : frontier 4 3 f2436_state_r8_1_2_4_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_2_4_2_0_0_3 : cutEval 4 f2436_state_r8_1_2_4_2_0_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_2_4_2_0_0_3]
  rfl
end ShanDenseSearch
