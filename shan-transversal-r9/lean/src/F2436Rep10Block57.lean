import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block56
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_3_4_0_1_1_0 : CutState := ⟨11,[145,10248,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[1090]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r10_1_3_4_0_1_1_0 : frontier 4 4 f2436_state_r10_1_3_4_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_1_0 : cutEval 4 f2436_state_r10_1_3_4_0_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_3_4_0_1_1_0]
  rfl
def f2436_state_r10_1_3_4_0_1_1_1 : CutState := ⟨11,[1041,10248,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,1036,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r10_1_3_4_0_1_1_1 : frontier 4 4 f2436_state_r10_1_3_4_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_1_1 : cutEval 4 f2436_state_r10_1_3_4_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_3_4_0_1_1_1]
  rfl
def f2436_state_r10_1_3_4_0_1_1_2 : CutState := ⟨11,[2065,10248,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[4116]),(false,[164,292]),(false,[2116,4164]),(false,[]),(false,[352,8288])],0,10⟩
theorem f2436_children_r10_1_3_4_0_1_1_2 : frontier 4 3 f2436_state_r10_1_3_4_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_1_2 : cutEval 4 f2436_state_r10_1_3_4_0_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_3_4_0_1_1_2]
  rfl
def f2436_state_r10_1_3_4_0_1_1_3 : CutState := ⟨11,[10248,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r10_1_3_4_0_1_1_3 : frontier 4 3 f2436_state_r10_1_3_4_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_1_3 : cutEval 4 f2436_state_r10_1_3_4_0_1_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_3_4_0_1_1_3]
  rfl
def f2436_state_r10_1_3_4_0_1_1 : CutState := ⟨12,[10248,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r10_1_3_4_0_1_1 : frontier 4 1 f2436_state_r10_1_3_4_0_1_1 = [f2436_state_r10_1_3_4_0_1_1_0, f2436_state_r10_1_3_4_0_1_1_1, f2436_state_r10_1_3_4_0_1_1_2, f2436_state_r10_1_3_4_0_1_1_3] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_1 : cutEval 4 f2436_state_r10_1_3_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_3_4_0_1_1]
  simp [f2436_done_r10_1_3_4_0_1_1_0, f2436_done_r10_1_3_4_0_1_1_1, f2436_done_r10_1_3_4_0_1_1_2, f2436_done_r10_1_3_4_0_1_1_3]
def f2436_state_r10_1_3_4_0_1_2 : CutState := ⟨12,[8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r10_1_3_4_0_1_2 : frontier 4 1 f2436_state_r10_1_3_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_2 : cutEval 4 f2436_state_r10_1_3_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_3_4_0_1_2]
  rfl
def f2436_state_r10_1_3_4_0_1 : CutState := ⟨13,[8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r10_1_3_4_0_1 : frontier 4 1 f2436_state_r10_1_3_4_0_1 = [f2436_state_r10_1_3_4_0_1_0, f2436_state_r10_1_3_4_0_1_1, f2436_state_r10_1_3_4_0_1_2] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1 : cutEval 4 f2436_state_r10_1_3_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_3_4_0_1]
  simp [f2436_done_r10_1_3_4_0_1_0, f2436_done_r10_1_3_4_0_1_1, f2436_done_r10_1_3_4_0_1_2]
def f2436_state_r10_1_3_4_0_2 : CutState := ⟨13,[8712,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r10_1_3_4_0_2 : frontier 4 5 f2436_state_r10_1_3_4_0_2 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_2 : cutEval 4 f2436_state_r10_1_3_4_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_1_3_4_0_2]
  rfl
end ShanDenseSearch
