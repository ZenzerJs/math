import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block05
import F2436Rep16Block06
import F2436Rep16Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_0_4_2 : CutState := ⟨13,[4616,2592,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r16_0_2_0_4_2 : frontier 4 2 f2436_state_r16_0_2_0_4_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_4_2 : cutEval 4 f2436_state_r16_0_2_0_4_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_0_2_0_4_2]
  rfl
def f2436_state_r16_0_2_0_4_3 : CutState := ⟨13,[2592,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r16_0_2_0_4_3 : frontier 4 1 f2436_state_r16_0_2_0_4_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_4_3 : cutEval 4 f2436_state_r16_0_2_0_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_4_3]
  rfl
def f2436_state_r16_0_2_0_4 : CutState := ⟨14,[2592,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r16_0_2_0_4 : frontier 4 1 f2436_state_r16_0_2_0_4 = [f2436_state_r16_0_2_0_4_0, f2436_state_r16_0_2_0_4_1, f2436_state_r16_0_2_0_4_2, f2436_state_r16_0_2_0_4_3] := by decide +kernel
theorem f2436_done_r16_0_2_0_4 : cutEval 4 f2436_state_r16_0_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_4]
  simp [f2436_done_r16_0_2_0_4_0, f2436_done_r16_0_2_0_4_1, f2436_done_r16_0_2_0_4_2, f2436_done_r16_0_2_0_4_3]
def f2436_state_r16_0_2_0_5 : CutState := ⟨14,[1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r16_0_2_0_5 : frontier 4 1 f2436_state_r16_0_2_0_5 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_5 : cutEval 4 f2436_state_r16_0_2_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_5]
  rfl
def f2436_state_r16_0_2_0 : CutState := ⟨15,[1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r16_0_2_0 : frontier 4 1 f2436_state_r16_0_2_0 = [f2436_state_r16_0_2_0_0, f2436_state_r16_0_2_0_1, f2436_state_r16_0_2_0_2, f2436_state_r16_0_2_0_3, f2436_state_r16_0_2_0_4, f2436_state_r16_0_2_0_5] := by decide +kernel
theorem f2436_done_r16_0_2_0 : cutEval 4 f2436_state_r16_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0]
  simp [f2436_done_r16_0_2_0_0, f2436_done_r16_0_2_0_1, f2436_done_r16_0_2_0_2, f2436_done_r16_0_2_0_3, f2436_done_r16_0_2_0_4, f2436_done_r16_0_2_0_5]
def f2436_state_r16_0_2_1_0_0_0 : CutState := ⟨12,[8708,4609,2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,4106]),(false,[1042,8210]),(false,[1058,8226]),(false,[]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r16_0_2_1_0_0_0 : frontier 4 4 f2436_state_r16_0_2_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_0_0_0 : cutEval 4 f2436_state_r16_0_2_1_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_0_0_0]
  rfl
def f2436_state_r16_0_2_1_0_0_1_0 : CutState := ⟨11,[145,8720,4609,2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,4106]),(false,[274,1042,4114]),(false,[1058,8226]),(false,[194,4162]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[2116]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r16_0_2_1_0_0_1_0 : frontier 4 3 f2436_state_r16_0_2_1_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_0_0_1_0 : cutEval 4 f2436_state_r16_0_2_1_0_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_1_0_0_1_0]
  rfl
def f2436_state_r16_0_2_1_0_0_1_1 : CutState := ⟨11,[1041,8720,4609,2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,4106]),(false,[146,274,4114]),(false,[1058,8226]),(false,[194,4162]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[2116]),(false,[208]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r16_0_2_1_0_0_1_1 : frontier 4 4 f2436_state_r16_0_2_1_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_0_0_1_1 : cutEval 4 f2436_state_r16_0_2_1_0_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_0_0_1_1]
  rfl
end ShanDenseSearch
