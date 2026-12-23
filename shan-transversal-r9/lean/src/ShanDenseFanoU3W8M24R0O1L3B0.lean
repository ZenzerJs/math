import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s76 : CutState := ⟨17,[2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s76 : frontier 4 6 w348s76 = [] := by decide +kernel
theorem w348c76 : cutEval 4 w348s76 = false := by
  rw [← frontier_correct 4 6,empty_w348s76]
  rfl
#print axioms w348c76
def w348s75 : CutState := ⟨17,[2576,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s75 : frontier 4 6 w348s75 = [] := by decide +kernel
theorem w348c75 : cutEval 4 w348s75 = false := by
  rw [← frontier_correct 4 6,empty_w348s75]
  rfl
#print axioms w348c75
def w348s77 : CutState := ⟨17,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s77 : frontier 4 6 w348s77 = [] := by decide +kernel
theorem w348c77 : cutEval 4 w348s77 = false := by
  rw [← frontier_correct 4 6,empty_w348s77]
  rfl
#print axioms w348c77
end ShanDenseSearch
