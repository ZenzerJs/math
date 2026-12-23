import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_0_3 : CutState := ⟨20,[2576,1537,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616,4640]),(true,[8708,8712,8736]),(true,[9220,9224,9232,9248]),(true,[6146,6152,6176]),(true,[10244,10248,10272]),(false,[137,4105,8201]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,8257]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[162,546,1058,2082,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[584,2120,4168]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_0_3_exact :
    (ownerCutU2W9 24 0 2)[3]? = some state_u2snap24_0_3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_0_3 : cutAt 4 (ownerCutU2W9 24 0 2) 3 = false := by
  unfold cutAt
  rw [u2snap24_0_3_exact]
  change cutEval 4 state_u2snap24_0_3 = false
  decide +kernel
#print axioms cut_u2_24_0_3
end ShanDenseSearch
