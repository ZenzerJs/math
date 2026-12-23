import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_1_4 : CutState := ⟨20,[2592,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720]),(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,4105]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,4161,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[584,2120,4168]),(false,[2128]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_1_4_exact :
    (ownerCutU2W9 24 1 2)[4]? = some state_u2snap24_1_4 := by decide +kernel
def u2snap24_1_4C0 : CutState := ⟨19,[4610,2592,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[8708,8720]),(true,[9218,9232,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,4105]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,4161]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[4164]),(false,[584,2120,4168]),(false,[2128]),(false,[224,352,1120,8288])],4,9⟩
def u2snap24_1_4C1 : CutState := ⟨19,[4612,2592,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8720]),(true,[9220,9232,9248]),(true,[6146,6152,6160]),(true,[10242,10244,10256]),(false,[137,4105]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,4161]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,8228]),(false,[196]),(false,[584,2120,4168]),(false,[2128]),(false,[224,352,1120,8288])],4,9⟩
def u2snap24_1_4C2 : CutState := ⟨19,[4616,2592,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9220,9232,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256]),(false,[137]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,4161,8257]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[2120]),(false,[]),(false,[224,1120])],4,9⟩
def u2snap24_1_4C3 : CutState := ⟨19,[2592,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,4105]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,4161,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[584,2120,4168]),(false,[2128]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_1_4_children :
    frontier 4 1 state_u2snap24_1_4 = [u2snap24_1_4C0,u2snap24_1_4C1,u2snap24_1_4C2,u2snap24_1_4C3] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap24_1_4_child0 : cutEval 4 u2snap24_1_4C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap24_1_4_child1 : cutEval 4 u2snap24_1_4C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap24_1_4_child2 : cutEval 4 u2snap24_1_4C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap24_1_4_child3 : cutEval 4 u2snap24_1_4C3 = false := by decide +kernel
theorem cut_u2_24_1_4 : cutAt 4 (ownerCutU2W9 24 1 2) 4 = false := by
  unfold cutAt
  rw [u2snap24_1_4_exact]
  change cutEval 4 state_u2snap24_1_4 = false
  rw [← frontier_correct 4 1, u2snap24_1_4_children]
  simp [u2snap24_1_4_child0, u2snap24_1_4_child1, u2snap24_1_4_child2, u2snap24_1_4_child3]
#print axioms cut_u2_24_1_4
end ShanDenseSearch
