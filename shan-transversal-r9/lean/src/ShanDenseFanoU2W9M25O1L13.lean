import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap25_1_13 : CutState := ⟨20,[2568,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256,10272]),(false,[137,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,1034,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[200,1096,4168]),(false,[2128]),(false,[])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_13_exact :
    (ownerCutU2W9 25 1 2)[13]? = some state_u2snap25_1_13 := by decide +kernel
def u2snap25_1_13C0 : CutState := ⟨19,[4609,2568,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256,10272]),(false,[137,1033]),(false,[145,8209]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,1034,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[200,1096,4168]),(false,[2128]),(false,[])],4,10⟩
def u2snap25_1_13C1 : CutState := ⟨19,[4610,2568,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9248]),(true,[6148,6160]),(true,[10242,10244,10256,10272]),(false,[137,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,1034]),(false,[146,274,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,1096,4168]),(false,[2128]),(false,[])],4,10⟩
def u2snap25_1_13C2 : CutState := ⟨19,[4612,2568,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9220,9248]),(true,[6146,6160]),(true,[10242,10244,10256,10272]),(false,[137,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,1034,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[200,1096,4168]),(false,[2128]),(false,[])],4,10⟩
def u2snap25_1_13C3 : CutState := ⟨19,[2568,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256,10272]),(false,[137,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,1034,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[200,1096,4168]),(false,[2128]),(false,[])],5,10⟩
set_option maxHeartbeats 0 in
theorem u2snap25_1_13_children :
    frontier 4 1 state_u2snap25_1_13 = [u2snap25_1_13C0,u2snap25_1_13C1,u2snap25_1_13C2,u2snap25_1_13C3] := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_13_child0 : cutEval 4 u2snap25_1_13C0 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_13_child1 : cutEval 4 u2snap25_1_13C1 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_13_child2 : cutEval 4 u2snap25_1_13C2 = false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem u2snap25_1_13_child3 : cutEval 4 u2snap25_1_13C3 = false := by decide +kernel
theorem cut_u2_25_1_13 : cutAt 4 (ownerCutU2W9 25 1 2) 13 = false := by
  unfold cutAt
  rw [u2snap25_1_13_exact]
  change cutEval 4 state_u2snap25_1_13 = false
  rw [← frontier_correct 4 1, u2snap25_1_13_children]
  simp [u2snap25_1_13_child0, u2snap25_1_13_child1, u2snap25_1_13_child2, u2snap25_1_13_child3]
#print axioms cut_u2_25_1_13
end ShanDenseSearch
