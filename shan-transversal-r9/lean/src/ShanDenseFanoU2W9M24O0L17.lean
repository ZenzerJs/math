import ShanDenseFanoU2W9SnapshotSupport
namespace ShanDenseSearch
def state_u2snap24_0_17 : CutState := ⟨20,[2564,1568,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616,4624]),(true,[8705,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6146,6152,6160,6176]),(true,[10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[200,584,1096,4168,8264]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem u2snap24_0_17_exact :
    (ownerCutU2W9 24 0 2)[17]? = some state_u2snap24_0_17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cut_u2_24_0_17 : cutAt 4 (ownerCutU2W9 24 0 2) 17 = false := by
  unfold cutAt
  rw [u2snap24_0_17_exact]
  change cutEval 4 state_u2snap24_0_17 = false
  decide +kernel
#print axioms cut_u2_24_0_17
end ShanDenseSearch
