import ShanDenseFanoMinusOrbitSemantic
import ShanDenseFanoMinusSix2433

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2522_0 : (orbFront 25 2 2 0 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2522_0
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2522_1 : (orbFront 25 2 2 1 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2522_1
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2522_2 : (orbFront 25 2 2 2 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2522_2
def depth_2522 (i : Nat) : Nat := ([0,0,0] : List Nat)[i]?.getD 0
set_option maxHeartbeats 3500000 in
theorem closedOrbit_2522 : orbitSix 25 2 2 = false := by
  apply orbitSix_from_fronts depth_2522
  intro i hi
  have hL : (reps6 2 2).length = 3 := by decide +kernel
  rw [hL] at hi
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl | rfl | rfl
  · exact close_2522_0
  · exact close_2522_1
  · exact close_2522_2
#print axioms closedOrbit_2522
end ShanDenseSemantics.FanoMinus


namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
def snap_2523_0 : List CutState := [{fuel:=12,old:=[196,322,577,7,56,3200,12416,5376,10496,9728,6656,385,642,772],slots:=[(false,[1033,2057,4105,8201]),(false,[1041,2065,4113,8209]),(false,[1057,2081,4129,8225]),(false,[1034,2058,4106,8202]),(false,[1042,2066,4114,8210]),(false,[1058,2082,4130,8226]),(false,[1036,2060,4108,8204]),(false,[1044,2068,4116,8212]),(false,[1060,2084,4132,8228]),(false,[1096,2120,4168,8264]),(false,[1104,2128,4176,8272]),(false,[1120,2144,4192,8288])],nf:=0,na:=11},{fuel:=12,old:=[322,577,7,56,3200,12416,5376,10496,9728,6656,385,642,772],slots:=[(false,[1033,2057,4105,8201]),(false,[1041,2065,4113,8209]),(false,[1057,2081,4129,8225]),(false,[1034,2058,4106,8202]),(false,[1042,2066,4114,8210]),(false,[1058,2082,4130,8226]),(false,[140,1036,2060,4108,8204]),(false,[148,1044,2068,4116,8212]),(false,[164,1060,2084,4132,8228]),(false,[200,1096,2120,4168,8264]),(false,[208,1104,2128,4176,8272]),(false,[224,1120,2144,4192,8288])],nf:=0,na:=12},{fuel:=12,old:=[196,577,7,56,3200,12416,5376,10496,9728,6656,385,642,772],slots:=[(false,[1033,2057,4105,8201]),(false,[1041,2065,4113,8209]),(false,[1057,2081,4129,8225]),(false,[266,1034,2058,4106,8202]),(false,[274,1042,2066,4114,8210]),(false,[290,1058,2082,4130,8226]),(false,[1036,2060,4108,8204]),(false,[1044,2068,4116,8212]),(false,[1060,2084,4132,8228]),(false,[328,1096,2120,4168,8264]),(false,[336,1104,2128,4176,8272]),(false,[352,1120,2144,4192,8288])],nf:=0,na:=12},{fuel:=12,old:=[577,7,56,3200,12416,5376,10496,9728,6656,385,642,772],slots:=[(false,[1033,2057,4105,8201]),(false,[1041,2065,4113,8209]),(false,[1057,2081,4129,8225]),(false,[266,1034,2058,4106,8202]),(false,[274,1042,2066,4114,8210]),(false,[290,1058,2082,4130,8226]),(false,[140,1036,2060,4108,8204]),(false,[148,1044,2068,4116,8212]),(false,[164,1060,2084,4132,8228]),(false,[200,328,1096,2120,4168,8264]),(false,[208,336,1104,2128,4176,8272]),(false,[224,352,1120,2144,4192,8288])],nf:=0,na:=13},{fuel:=12,old:=[196,322,7,56,3200,12416,5376,10496,9728,6656,385,642,772],slots:=[(false,[1034,2058,4106,8202]),(false,[1042,2066,4114,8210]),(false,[1058,2082,4130,8226]),(false,[521,1033,2057,4105,8201]),(false,[529,1041,2065,4113,8209]),(false,[545,1057,2081,4129,8225]),(false,[1036,2060,4108,8204]),(false,[1044,2068,4116,8212]),(false,[1060,2084,4132,8228]),(false,[584,1096,2120,4168,8264]),(false,[592,1104,2128,4176,8272]),(false,[608,1120,2144,4192,8288])],nf:=0,na:=12},{fuel:=12,old:=[322,7,56,3200,12416,5376,10496,9728,6656,385,642,772],slots:=[(false,[1034,2058,4106,8202]),(false,[1042,2066,4114,8210]),(false,[1058,2082,4130,8226]),(false,[521,1033,2057,4105,8201]),(false,[529,1041,2065,4113,8209]),(false,[545,1057,2081,4129,8225]),(false,[140,1036,2060,4108,8204]),(false,[148,1044,2068,4116,8212]),(false,[164,1060,2084,4132,8228]),(false,[200,584,1096,2120,4168,8264]),(false,[208,592,1104,2128,4176,8272]),(false,[224,608,1120,2144,4192,8288])],nf:=0,na:=13}]
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem pin_2523_0 : orbFront 25 2 3 0 3 = snap_2523_0 := by decide +kernel
#print axioms pin_2523_0
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem leaf_2523_0_0 : turboAt 6 snap_2523_0 0 = false := by decide +kernel
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem leaf_2523_0_1 : turboAt 6 snap_2523_0 1 = false := by decide +kernel
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem leaf_2523_0_2 : turboAt 6 snap_2523_0 2 = false := by decide +kernel
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem leaf_2523_0_3 : turboAt 6 snap_2523_0 3 = false := by decide +kernel
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem leaf_2523_0_4 : turboAt 6 snap_2523_0 4 = false := by decide +kernel
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem leaf_2523_0_5 : turboAt 6 snap_2523_0 5 = false := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem close_2523_0 : (orbFront 25 2 3 0 3).any (turboEval 6) = false := by
  rw [pin_2523_0]
  apply turboAny_false
  intro j hj
  have hL : snap_2523_0.length = 6 := by decide +kernel
  rw [hL] at hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf_2523_0_0
  · exact leaf_2523_0_1
  · exact leaf_2523_0_2
  · exact leaf_2523_0_3
  · exact leaf_2523_0_4
  · exact leaf_2523_0_5
#print axioms close_2523_0
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2523_1 : (orbFront 25 2 3 1 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2523_1
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2523_2 : (orbFront 25 2 3 2 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2523_2
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2523_3 : (orbFront 25 2 3 3 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2523_3
def depth_2523 (i : Nat) : Nat := ([3,0,0,0] : List Nat)[i]?.getD 0
set_option maxHeartbeats 3500000 in
theorem closedOrbit_2523 : orbitSix 25 2 3 = false := by
  apply orbitSix_from_fronts depth_2523
  intro i hi
  have hL : (reps6 2 3).length = 4 := by decide +kernel
  rw [hL] at hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact close_2523_0
  · exact close_2523_1
  · exact close_2523_2
  · exact close_2523_3
#print axioms closedOrbit_2523
end ShanDenseSemantics.FanoMinus


namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_0 : (orbFront 24 3 3 0 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_0
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_1 : (orbFront 24 3 3 1 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_1
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_2 : (orbFront 24 3 3 2 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_2
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_3 : (orbFront 24 3 3 3 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_3
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_4 : (orbFront 24 3 3 4 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_4
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_5 : (orbFront 24 3 3 5 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_5
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_6 : (orbFront 24 3 3 6 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_6
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_7 : (orbFront 24 3 3 7 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_7
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_8 : (orbFront 24 3 3 8 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_8
set_option maxRecDepth 8500 in
set_option maxHeartbeats 5500000 in
theorem close_2433_9 : (orbFront 24 3 3 9 0).any (turboEval 6) = false := by decide +kernel
#print axioms close_2433_9
def depth_2433 (i : Nat) : Nat := ([0,0,0,0,0,0,0,0,0,0] : List Nat)[i]?.getD 0
set_option maxHeartbeats 3500000 in
theorem closedOrbit_2433 : orbitSix 24 3 3 = false := by
  apply orbitSix_from_fronts depth_2433
  intro i hi
  have hL : (reps6 3 3).length = 10 := by decide +kernel
  rw [hL] at hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_2433_0
  · exact close_2433_1
  · exact close_2433_2
  · exact close_2433_3
  · exact close_2433_4
  · exact close_2433_5
  · exact close_2433_6
  · exact close_2433_7
  · exact close_2433_8
  · exact close_2433_9
#print axioms closedOrbit_2433
end ShanDenseSemantics.FanoMinus
