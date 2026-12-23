import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap25_1_14 : CutState := ⟨20,[2592,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[584,4168]),(false,[2128]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_14_exact :
    (ownerCutU2W9 25 1 2)[14]? = some state_u2snap25_1_14 := by decide +kernel
def u2snap25_1_14C0 : CutState := ⟨19,[4609,2592,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8708]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,1033]),(false,[145,8209]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[584,4168]),(false,[2128]),(false,[1120,8288])],4,10⟩
def u2snap25_1_14C1 : CutState := ⟨19,[4610,2592,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708]),(true,[9217,9218,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[2116,4164]),(false,[584,4168]),(false,[2128]),(false,[1120,8288])],4,10⟩
def u2snap25_1_14C2 : CutState := ⟨19,[4612,2592,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706]),(true,[9217,9220,9248]),(true,[6146,6152,6160]),(true,[10242,10244,10256]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[584,4168]),(false,[2128]),(false,[1120,8288])],4,10⟩
def u2snap25_1_14C3 : CutState := ⟨19,[4616,2592,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8708]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256]),(false,[137,1033]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[]),(false,[1120])],4,10⟩
def u2snap25_1_14C4 : CutState := ⟨19,[2592,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8708]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[584,4168]),(false,[2128]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_14_children :
    frontier 4 1 state_u2snap25_1_14 = [u2snap25_1_14C0,u2snap25_1_14C1,u2snap25_1_14C2,u2snap25_1_14C3,u2snap25_1_14C4] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_14_child0 : cutEval 4 u2snap25_1_14C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_14_child1 : cutEval 4 u2snap25_1_14C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_14_child2 : cutEval 4 u2snap25_1_14C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_14_child3 : cutEval 4 u2snap25_1_14C3 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_14_child4 : cutEval 4 u2snap25_1_14C4 = false := by decide +kernel
theorem cut_u2_25_1_14 : cutAt 4 (ownerCutU2W9 25 1 2) 14 = false := by
  unfold cutAt
  rw [u2snap25_1_14_exact]
  change cutEval 4 state_u2snap25_1_14 = false
  rw [← frontier_correct 4 1, u2snap25_1_14_children]
  simp [u2snap25_1_14_child0, u2snap25_1_14_child1, u2snap25_1_14_child2, u2snap25_1_14_child3, u2snap25_1_14_child4]
#print axioms cut_u2_25_1_14
end ShanDenseSearch
