import B51ThreeCommon5443D151733Rows0_0
import B51ThreeCommon5443D151733Rows0_8
import B51ThreeCommon5443D151733Rows1_0
import B51ThreeCommon5443D151733Rows1_8
import B51ThreeCommon5443D151733Rows2_0
import B51ThreeCommon5443D151733Rows2_8
import B51ThreeCommon5443D151733Rows2_16
import B51ThreeCommon5443D151733Rows2_24
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

theorem d33Checked0 : (d33N1Rep d33S0).all (d33Check d33S0)=true := by
  change ([[10,36,320,640],[10,68,288,640],[10,132,288,576],[10,260,160,576],[34,68,264,640],[34,132,264,576],[34,260,72,640],[34,260,136,576],[66,132,264,544],[66,260,40,640],[66,260,136,544],[66,260,520,160],[130,260,40,576],[130,260,72,544],[258,516,72,160]] : List (List Nat)).all (d33Check d33S0)=true
  simp only [List.all_cons,List.all_nil,d33Check_0_0,d33Check_0_1,d33Check_0_2,d33Check_0_3,d33Check_0_4,d33Check_0_5,d33Check_0_6,d33Check_0_7,d33Check_0_8,d33Check_0_9,d33Check_0_10,d33Check_0_11,d33Check_0_12,d33Check_0_13,d33Check_0_14,Bool.and_self]

theorem d33Checked1 : (d33N1Rep d33S1).all (d33Check d33S1)=true := by
  change ([[10,36,320,640],[10,68,288,640],[10,132,288,576],[10,260,544,192],[34,68,264,640],[34,132,264,576],[34,260,72,640],[34,260,136,576],[34,260,520,192],[66,132,264,544],[66,260,40,640],[66,260,136,544],[130,260,40,576],[130,260,72,544],[258,516,40,192]] : List (List Nat)).all (d33Check d33S1)=true
  simp only [List.all_cons,List.all_nil,d33Check_1_0,d33Check_1_1,d33Check_1_2,d33Check_1_3,d33Check_1_4,d33Check_1_5,d33Check_1_6,d33Check_1_7,d33Check_1_8,d33Check_1_9,d33Check_1_10,d33Check_1_11,d33Check_1_12,d33Check_1_13,d33Check_1_14,Bool.and_self]

theorem d33Checked2 : (d33N1Rep d33S2).all (d33Check d33S2)=true := by
  change ([[10,36,192,768],[10,36,320,640],[10,68,160,768],[10,68,544,384],[10,132,544,320],[10,260,544,192],[10,516,160,320],[34,68,136,768],[34,68,264,640],[34,68,520,384],[34,132,72,768],[34,132,520,320],[34,260,72,640],[34,260,520,192],[34,516,72,384],[34,516,136,320],[34,516,264,192],[66,132,40,768],[66,132,264,544],[66,260,40,640],[66,260,136,544],[66,260,520,160],[66,516,40,384],[66,516,264,160],[130,260,72,544],[130,516,40,320],[258,516,40,192],[258,516,72,160]] : List (List Nat)).all (d33Check d33S2)=true
  simp only [List.all_cons,List.all_nil,d33Check_2_0,d33Check_2_1,d33Check_2_2,d33Check_2_3,d33Check_2_4,d33Check_2_5,d33Check_2_6,d33Check_2_7,d33Check_2_8,d33Check_2_9,d33Check_2_10,d33Check_2_11,d33Check_2_12,d33Check_2_13,d33Check_2_14,d33Check_2_15,d33Check_2_16,d33Check_2_17,d33Check_2_18,d33Check_2_19,d33Check_2_20,d33Check_2_21,d33Check_2_22,d33Check_2_23,d33Check_2_24,d33Check_2_25,d33Check_2_26,d33Check_2_27,Bool.and_self]
theorem d33Numeric {S N M A : List Nat}
    (hS : S=d33S0∨S=d33S1∨S=d33S2) (hN : N∈d33N1Rep S) (hM : M∈d33N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : pinRainbow A S N M=true := by
  have hh : (d33N1Rep S).all (d33Check S)=true := by
    rcases hS with rfl|rfl|rfl
    · exact d33Checked0
    · exact d33Checked1
    · exact d33Checked2
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simpa [hAM,hSMA,hNMA] using ht

#print axioms d33Hue_normalize
#print axioms d33_short_normalize
#print axioms d33_near_normalize
#print axioms d33Numeric
end B51ThreeCommon
