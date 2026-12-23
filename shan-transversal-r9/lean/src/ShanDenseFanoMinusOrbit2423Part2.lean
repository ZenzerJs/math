import ShanDenseFanoMinusOrbitSemantic
import ShanDenseFanoMinusSix2433
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
def stateD_2423_2_0 : CutState := {fuel:=11,old:=[1096,196,7,56,3200,12416,5376,10496,9728,6656,385,642,832],slots:=[(false,[2128,4176,8272]),(false,[2144,4192,8288]),(false,[521,2057,4105,8201]),(false,[529,1041,2065,8209]),(false,[545,1057,2081,8225]),(false,[266,2058,4106,8202]),(false,[274,1042,2066,4114]),(false,[290,1058,2082,4130]),(false,[268,524,2060,4108,8204]),(false,[276,532,1044,2068]),(false,[292,548,1060,2084])],nf:=0,na:=11}
def stateD_2423_2_1 : CutState := {fuel:=11,old:=[2120,196,7,56,3200,12416,5376,10496,9728,6656,385,642,832],slots:=[(false,[1104,4176,8272]),(false,[1120,4192,8288]),(false,[521,1033,4105,8201]),(false,[529,1041,2065,4113]),(false,[545,1057,2081,4129]),(false,[266,1034,4106,8202]),(false,[274,1042,2066,8210]),(false,[290,1058,2082,8226]),(false,[268,524,1036,4108,8204]),(false,[276,532,1044,2068]),(false,[292,548,1060,2084])],nf:=0,na:=11}
def stateD_2423_2_2 : CutState := {fuel:=11,old:=[4168,196,7,56,3200,12416,5376,10496,9728,6656,385,642,832],slots:=[(false,[1104,2128,8272]),(false,[1120,2144,8288]),(false,[521,1033,2057,8201]),(false,[529,2065,4113,8209]),(false,[545,2081,4129,8225]),(false,[266,1034,2058,8202]),(false,[274,1042,4114,8210]),(false,[290,1058,4130,8226]),(false,[268,524,1036,2060,8204]),(false,[276,532,4116,8212]),(false,[292,548,4132,8228])],nf:=0,na:=11}
def stateD_2423_2_3 : CutState := {fuel:=11,old:=[8264,196,7,56,3200,12416,5376,10496,9728,6656,385,642,832],slots:=[(false,[1104,2128,4176]),(false,[1120,2144,4192]),(false,[521,1033,2057,4105]),(false,[529,1041,4113,8209]),(false,[545,1057,4129,8225]),(false,[266,1034,2058,4106]),(false,[274,2066,4114,8210]),(false,[290,2082,4130,8226]),(false,[268,524,1036,2060,4108]),(false,[276,532,4116,8212]),(false,[292,548,4132,8228])],nf:=0,na:=11}
def stateD_2423_2_4 : CutState := {fuel:=11,old:=[196,7,56,3200,12416,5376,10496,9728,6656,385,642,832],slots:=[(false,[1104,2128,4176,8272]),(false,[1120,2144,4192,8288]),(false,[521,1033,2057,4105,8201]),(false,[529,1041,2065,4113,8209]),(false,[545,1057,2081,4129,8225]),(false,[266,1034,2058,4106,8202]),(false,[274,1042,2066,4114,8210]),(false,[290,1058,2082,4130,8226]),(false,[268,524,1036,2060,4108,8204]),(false,[276,532,1044,2068,4116,8212]),(false,[292,548,1060,2084,4132,8228])],nf:=0,na:=12}
def allD_2423_2 : List CutState := [stateD_2423_2_0,stateD_2423_2_1,stateD_2423_2_2,stateD_2423_2_3,stateD_2423_2_4]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
theorem pinD_2423_2 : orbFront 24 2 3 2 4 = allD_2423_2 := by decide +kernel
#print axioms pinD_2423_2
set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
theorem leafD_2423_2_0 : turboEval 6 stateD_2423_2_0=false := by decide +kernel
set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
theorem leafD_2423_2_1 : turboEval 6 stateD_2423_2_1=false := by decide +kernel
set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
theorem leafD_2423_2_2 : turboEval 6 stateD_2423_2_2=false := by decide +kernel
set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
theorem leafD_2423_2_3 : turboEval 6 stateD_2423_2_3=false := by decide +kernel
set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
theorem leafD_2423_2_4 : turboEval 6 stateD_2423_2_4=false := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem closeD_2423_2 : (orbFront 24 2 3 2 4).any (turboEval 6) = false := by
  rw [pinD_2423_2]
  apply turboAny_false
  intro j hj
  have hL : allD_2423_2.length = 5 := by rfl
  rw [hL] at hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact leafD_2423_2_0
  · exact leafD_2423_2_1
  · exact leafD_2423_2_2
  · exact leafD_2423_2_3
  · exact leafD_2423_2_4
#print axioms closeD_2423_2
end ShanDenseSemantics.FanoMinus
