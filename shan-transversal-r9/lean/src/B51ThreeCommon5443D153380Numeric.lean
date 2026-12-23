import B51ThreeCommon5443D153380Rows0_0
import B51ThreeCommon5443D153380Rows0_8
import B51ThreeCommon5443D153380Rows1_0
import B51ThreeCommon5443D153380Rows1_8
import B51ThreeCommon5443D153380Rows2_0
import B51ThreeCommon5443D153380Rows2_8
import B51ThreeCommon5443D153380Rows2_16
import B51ThreeCommon5443D153380Rows2_24
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

theorem d80Checked0 : (d80N1Rep d80S0).all (d80Check d80S0)=true := by
  change ([[10,20,320,640],[10,68,272,640],[10,132,272,576],[10,260,80,640],[10,260,144,576],[18,68,264,640],[18,132,264,576],[18,260,72,640],[18,260,136,576],[66,132,264,528],[66,260,136,528],[66,260,520,144],[130,260,72,528],[130,260,520,80],[258,516,72,144],[258,516,136,80]] : List (List Nat)).all (d80Check d80S0)=true
  simp only [List.all_cons,List.all_nil,d80Check_0_0,d80Check_0_1,d80Check_0_2,d80Check_0_3,d80Check_0_4,d80Check_0_5,d80Check_0_6,d80Check_0_7,d80Check_0_8,d80Check_0_9,d80Check_0_10,d80Check_0_11,d80Check_0_12,d80Check_0_13,d80Check_0_14,d80Check_0_15,Bool.and_self]

theorem d80Checked1 : (d80N1Rep d80S1).all (d80Check d80S1)=true := by
  change ([[10,20,320,640],[10,68,272,640],[10,132,272,576],[10,260,144,576],[10,260,528,192],[18,68,264,640],[18,132,264,576],[18,260,72,640],[18,260,136,576],[18,260,520,192],[66,132,264,528],[66,260,136,528],[66,260,520,144],[130,260,72,528],[258,516,72,144]] : List (List Nat)).all (d80Check d80S1)=true
  simp only [List.all_cons,List.all_nil,d80Check_1_0,d80Check_1_1,d80Check_1_2,d80Check_1_3,d80Check_1_4,d80Check_1_5,d80Check_1_6,d80Check_1_7,d80Check_1_8,d80Check_1_9,d80Check_1_10,d80Check_1_11,d80Check_1_12,d80Check_1_13,d80Check_1_14,Bool.and_self]

theorem d80Checked2 : (d80N1Rep d80S2).all (d80Check d80S2)=true := by
  change ([[10,20,192,768],[10,20,320,640],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,528,320],[10,260,80,640],[10,260,528,192],[10,516,80,384],[10,516,272,192],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,516,136,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,516,136,80]] : List (List Nat)).all (d80Check d80S2)=true
  simp only [List.all_cons,List.all_nil,d80Check_2_0,d80Check_2_1,d80Check_2_2,d80Check_2_3,d80Check_2_4,d80Check_2_5,d80Check_2_6,d80Check_2_7,d80Check_2_8,d80Check_2_9,d80Check_2_10,d80Check_2_11,d80Check_2_12,d80Check_2_13,d80Check_2_14,d80Check_2_15,d80Check_2_16,d80Check_2_17,d80Check_2_18,d80Check_2_19,d80Check_2_20,d80Check_2_21,d80Check_2_22,d80Check_2_23,d80Check_2_24,d80Check_2_25,d80Check_2_26,d80Check_2_27,d80Check_2_28,Bool.and_self]
theorem d80Numeric {S N M A : List Nat}
    (hS : S=d80S0∨S=d80S1∨S=d80S2) (hN : N∈d80N1Rep S) (hM : M∈d80N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : pinRainbow A S N M=true := by
  have hh : (d80N1Rep S).all (d80Check S)=true := by
    rcases hS with rfl|rfl|rfl
    · exact d80Checked0
    · exact d80Checked1
    · exact d80Checked2
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simpa [hAM,hSMA,hNMA] using ht

#print axioms d80Hue_normalize
#print axioms d80_short_normalize
#print axioms d80_near_normalize
#print axioms d80Numeric
theorem d80Partition_0 : d80PairBudget d80S0=581 := by
  rw [←d80PairBudgetFast_eq]
  change (([[10,20,320,640],[10,68,272,640],[10,132,272,576],[10,260,80,640],[10,260,144,576],[18,68,264,640],[18,132,264,576],[18,260,72,640],[18,260,136,576],[66,132,264,528],[66,260,136,528],[66,260,520,144],[130,260,72,528],[130,260,520,80],[258,516,72,144],[258,516,136,80]] : List (List Nat)).map (d80CaseBudgetFast d80S0)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d80CaseBudget_0_0,d80CaseBudget_0_1,d80CaseBudget_0_2,d80CaseBudget_0_3,d80CaseBudget_0_4,d80CaseBudget_0_5,d80CaseBudget_0_6,d80CaseBudget_0_7,d80CaseBudget_0_8,d80CaseBudget_0_9,d80CaseBudget_0_10,d80CaseBudget_0_11,d80CaseBudget_0_12,d80CaseBudget_0_13,d80CaseBudget_0_14,d80CaseBudget_0_15] <;> decide +kernel
theorem d80Partition_1 : d80PairBudget d80S1=207 := by
  rw [←d80PairBudgetFast_eq]
  change (([[10,20,320,640],[10,68,272,640],[10,132,272,576],[10,260,144,576],[10,260,528,192],[18,68,264,640],[18,132,264,576],[18,260,72,640],[18,260,136,576],[18,260,520,192],[66,132,264,528],[66,260,136,528],[66,260,520,144],[130,260,72,528],[258,516,72,144]] : List (List Nat)).map (d80CaseBudgetFast d80S1)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d80CaseBudget_1_0,d80CaseBudget_1_1,d80CaseBudget_1_2,d80CaseBudget_1_3,d80CaseBudget_1_4,d80CaseBudget_1_5,d80CaseBudget_1_6,d80CaseBudget_1_7,d80CaseBudget_1_8,d80CaseBudget_1_9,d80CaseBudget_1_10,d80CaseBudget_1_11,d80CaseBudget_1_12,d80CaseBudget_1_13,d80CaseBudget_1_14] <;> decide +kernel
theorem d80Partition_2 : d80PairBudget d80S2=604 := by
  rw [←d80PairBudgetFast_eq]
  change (([[10,20,192,768],[10,20,320,640],[10,68,272,640],[10,68,528,384],[10,132,80,768],[10,132,528,320],[10,260,80,640],[10,260,528,192],[10,516,80,384],[10,516,272,192],[18,68,136,768],[18,68,264,640],[18,68,520,384],[18,132,72,768],[18,132,520,320],[18,260,72,640],[18,260,520,192],[18,516,72,384],[18,516,136,320],[18,516,264,192],[66,132,264,528],[66,132,520,272],[66,260,136,528],[66,516,136,272],[130,260,72,528],[130,260,520,80],[130,516,72,272],[130,516,264,80],[258,516,136,80]] : List (List Nat)).map (d80CaseBudgetFast d80S2)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d80CaseBudget_2_0,d80CaseBudget_2_1,d80CaseBudget_2_2,d80CaseBudget_2_3,d80CaseBudget_2_4,d80CaseBudget_2_5,d80CaseBudget_2_6,d80CaseBudget_2_7,d80CaseBudget_2_8,d80CaseBudget_2_9,d80CaseBudget_2_10,d80CaseBudget_2_11,d80CaseBudget_2_12,d80CaseBudget_2_13,d80CaseBudget_2_14,d80CaseBudget_2_15,d80CaseBudget_2_16,d80CaseBudget_2_17,d80CaseBudget_2_18,d80CaseBudget_2_19,d80CaseBudget_2_20,d80CaseBudget_2_21,d80CaseBudget_2_22,d80CaseBudget_2_23,d80CaseBudget_2_24,d80CaseBudget_2_25,d80CaseBudget_2_26,d80CaseBudget_2_27,d80CaseBudget_2_28] <;> decide +kernel
theorem d80Partitions_checked : [d80PairBudget d80S0,d80PairBudget d80S1,d80PairBudget d80S2]=[581,207,604] := by
  rw [d80Partition_0,d80Partition_1,d80Partition_2]
#print axioms d80Partitions_checked
end B51ThreeCommon
