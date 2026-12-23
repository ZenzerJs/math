import B51ThreeCommon5443D153365Rows0_0
import B51ThreeCommon5443D153365Rows0_8
import B51ThreeCommon5443D153365Rows1_0
import B51ThreeCommon5443D153365Rows1_8
import B51ThreeCommon5443D153365Rows2_0
import B51ThreeCommon5443D153365Rows2_8
import B51ThreeCommon5443D153365Rows2_16
import B51ThreeCommon5443D153365Rows2_24
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

theorem d65Checked0 : (d65N1Rep d65S0).all (d65Check d65S0)=true := by
  change ([[10,20,320,640],[10,68,272,640],[10,132,272,576],[10,260,80,640],[10,260,144,576],[18,68,264,640],[18,132,264,576],[18,260,72,640],[18,260,136,576],[66,132,264,528],[66,260,136,528],[66,260,520,144],[130,260,72,528],[130,260,520,80],[258,516,72,144],[258,516,136,80]] : List (List Nat)).all (d65Check d65S0)=true
  simp only [List.all_cons,List.all_nil,d65Check_0_0,d65Check_0_1,d65Check_0_2,d65Check_0_3,d65Check_0_4,d65Check_0_5,d65Check_0_6,d65Check_0_7,d65Check_0_8,d65Check_0_9,d65Check_0_10,d65Check_0_11,d65Check_0_12,d65Check_0_13,d65Check_0_14,d65Check_0_15,Bool.and_self]

theorem d65Checked1 : (d65N1Rep d65S1).all (d65Check d65S1)=true := by
  change ([[10,20,320,640],[10,68,272,640],[10,132,272,576],[10,260,144,576],[10,260,528,192],[18,68,264,640],[18,132,264,576],[18,260,72,640],[18,260,136,576],[18,260,520,192],[66,132,264,528],[66,260,136,528],[66,260,520,144],[130,260,72,528],[258,516,72,144]] : List (List Nat)).all (d65Check d65S1)=true
  simp only [List.all_cons,List.all_nil,d65Check_1_0,d65Check_1_1,d65Check_1_2,d65Check_1_3,d65Check_1_4,d65Check_1_5,d65Check_1_6,d65Check_1_7,d65Check_1_8,d65Check_1_9,d65Check_1_10,d65Check_1_11,d65Check_1_12,d65Check_1_13,d65Check_1_14,Bool.and_self]

theorem d65Checked2 : (d65N1Rep d65S2).all (d65Check d65S2)=true := by
  change ([[10,20,192,768],[10,20,320,640],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,528,320],[10,260,80,640],[10,260,528,192],[10,516,80,384],[10,516,272,192],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,516,136,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,516,136,80]] : List (List Nat)).all (d65Check d65S2)=true
  simp only [List.all_cons,List.all_nil,d65Check_2_0,d65Check_2_1,d65Check_2_2,d65Check_2_3,d65Check_2_4,d65Check_2_5,d65Check_2_6,d65Check_2_7,d65Check_2_8,d65Check_2_9,d65Check_2_10,d65Check_2_11,d65Check_2_12,d65Check_2_13,d65Check_2_14,d65Check_2_15,d65Check_2_16,d65Check_2_17,d65Check_2_18,d65Check_2_19,d65Check_2_20,d65Check_2_21,d65Check_2_22,d65Check_2_23,d65Check_2_24,d65Check_2_25,d65Check_2_26,d65Check_2_27,d65Check_2_28,Bool.and_self]
theorem d65Numeric {S N M A : List Nat}
    (hS : S=d65S0∨S=d65S1∨S=d65S2) (hN : N∈d65N1Rep S) (hM : M∈d65N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : False := by
  have hh : (d65N1Rep S).all (d65Check S)=true := by
    rcases hS with rfl|rfl|rfl
    · exact d65Checked0
    · exact d65Checked1
    · exact d65Checked2
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simp [hAM,hSMA,hNMA] at ht

#print axioms d65Hue_normalize
#print axioms d65_short_normalize
#print axioms d65_near_normalize
#print axioms d65Numeric
end B51ThreeCommon
