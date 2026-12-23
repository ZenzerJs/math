import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s177 : CutState := ⟨16,[4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s177 : frontier 4 5 w348s177 = [] := by decide +kernel
theorem w348c177 : cutEval 4 w348s177 = false := by
  rw [← frontier_correct 4 5,empty_w348s177]
  rfl
#print axioms w348c177
def w348s176 : CutState := ⟨16,[4609,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9218,9224,9232,9248]),(true,[6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s176 : frontier 4 5 w348s176 = [] := by decide +kernel
theorem w348c176 : cutEval 4 w348s176 = false := by
  rw [← frontier_correct 4 5,empty_w348s176]
  rfl
#print axioms w348c176
def w348s178 : CutState := ⟨16,[4624,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[9218,9224,9232]),(true,[6145,6148,6152]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[4132]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,1120,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s178 : frontier 4 5 w348s178 = [] := by decide +kernel
theorem w348c178 : cutEval 4 w348s178 = false := by
  rw [← frontier_correct 4 5,empty_w348s178]
  rfl
#print axioms w348c178
end ShanDenseSearch
