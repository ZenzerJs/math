import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block138
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_4_0_1_3_1_1 : CutState := ⟨11,[273,10248,9232,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[268,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r8_1_4_0_1_3_1_1 : frontier 4 3 f2436_state_r8_1_4_0_1_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_3_1_1 : cutEval 4 f2436_state_r8_1_4_0_1_3_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_4_0_1_3_1_1]
  rfl
def f2436_state_r8_1_4_0_1_3_1_2 : CutState := ⟨11,[2065,10248,9232,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[268,1036,4108]),(false,[4116]),(false,[292]),(false,[2116,4164]),(false,[]),(false,[352,8288])],0,10⟩
theorem f2436_children_r8_1_4_0_1_3_1_2 : frontier 4 2 f2436_state_r8_1_4_0_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_3_1_2 : cutEval 4 f2436_state_r8_1_4_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_4_0_1_3_1_2]
  rfl
def f2436_state_r8_1_4_0_1_3_1_3 : CutState := ⟨11,[10248,9232,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[268,1036,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_1_4_0_1_3_1_3 : frontier 4 3 f2436_state_r8_1_4_0_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_3_1_3 : cutEval 4 f2436_state_r8_1_4_0_1_3_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_4_0_1_3_1_3]
  rfl
def f2436_state_r8_1_4_0_1_3_1 : CutState := ⟨12,[10248,9232,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[268,1036,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_1_4_0_1_3_1 : frontier 4 1 f2436_state_r8_1_4_0_1_3_1 = [f2436_state_r8_1_4_0_1_3_1_0, f2436_state_r8_1_4_0_1_3_1_1, f2436_state_r8_1_4_0_1_3_1_2, f2436_state_r8_1_4_0_1_3_1_3] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_3_1 : cutEval 4 f2436_state_r8_1_4_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_1_3_1]
  simp [f2436_done_r8_1_4_0_1_3_1_0, f2436_done_r8_1_4_0_1_3_1_1, f2436_done_r8_1_4_0_1_3_1_2, f2436_done_r8_1_4_0_1_3_1_3]
def f2436_state_r8_1_4_0_1_3_2 : CutState := ⟨12,[9232,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r8_1_4_0_1_3_2 : frontier 4 1 f2436_state_r8_1_4_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_3_2 : cutEval 4 f2436_state_r8_1_4_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_1_3_2]
  rfl
def f2436_state_r8_1_4_0_1_3 : CutState := ⟨13,[9232,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r8_1_4_0_1_3 : frontier 4 1 f2436_state_r8_1_4_0_1_3 = [f2436_state_r8_1_4_0_1_3_0, f2436_state_r8_1_4_0_1_3_1, f2436_state_r8_1_4_0_1_3_2] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_3 : cutEval 4 f2436_state_r8_1_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_1_3]
  simp [f2436_done_r8_1_4_0_1_3_0, f2436_done_r8_1_4_0_1_3_1, f2436_done_r8_1_4_0_1_3_2]
def f2436_state_r8_1_4_0_1_4 : CutState := ⟨13,[9248,8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[]),(false,[164,292,4132]),(false,[2116,4164]),(false,[592]),(false,[224,352,4192])],1,11⟩
theorem f2436_children_r8_1_4_0_1_4 : frontier 4 1 f2436_state_r8_1_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_4 : cutEval 4 f2436_state_r8_1_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_1_4]
  rfl
def f2436_state_r8_1_4_0_1_5 : CutState := ⟨13,[8708,4609,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_1_4_0_1_5 : frontier 4 1 f2436_state_r8_1_4_0_1_5 = [] := by decide +kernel
theorem f2436_done_r8_1_4_0_1_5 : cutEval 4 f2436_state_r8_1_4_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_0_1_5]
  rfl
end ShanDenseSearch
