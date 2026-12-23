import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s82 : CutState := ⟨17,[2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s82 : frontier 4 6 w38s82 = [] := by decide +kernel
theorem w38c82 : cutEval 4 w38s82 = false := by
  rw [← frontier_correct 4 6,empty_w38s82]
  rfl
#print axioms w38c82
def w38s81 : CutState := ⟨17,[2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s81 : frontier 4 6 w38s81 = [] := by decide +kernel
theorem w38c81 : cutEval 4 w38s81 = false := by
  rw [← frontier_correct 4 6,empty_w38s81]
  rfl
#print axioms w38c81
def w38s83 : CutState := ⟨17,[2592,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s83 : frontier 4 6 w38s83 = [] := by decide +kernel
theorem w38c83 : cutEval 4 w38s83 = false := by
  rw [← frontier_correct 4 6,empty_w38s83]
  rfl
#print axioms w38c83
def w38s84 : CutState := ⟨17,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s84 : frontier 4 6 w38s84 = [] := by decide +kernel
theorem w38c84 : cutEval 4 w38s84 = false := by
  rw [← frontier_correct 4 6,empty_w38s84]
  rfl
#print axioms w38c84
end ShanDenseSearch
