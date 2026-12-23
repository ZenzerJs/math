import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_1_3 : CutState := ⟨20,[2576,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8736]),(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[137,4105]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,4161,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[584,2120,4168]),(false,[208,336,1104,8272]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_1_3_exact :
    (ownerCutU2W9 24 1 2)[3]? = some state_u2snap24_1_3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_1_3 : cutAt 4 (ownerCutU2W9 24 1 2) 3 = false := by
  unfold cutAt
  rw [u2snap24_1_3_exact]
  change cutEval 4 state_u2snap24_1_3 = false
  decide +kernel
#print axioms cut_u2_24_1_3
end ShanDenseSearch
