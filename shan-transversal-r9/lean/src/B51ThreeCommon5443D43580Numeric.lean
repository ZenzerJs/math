import B51ThreeCommon5443D43580Rows0_0
import B51ThreeCommon5443D43580Rows0_8
import B51ThreeCommon5443D43580Rows0_16
import B51ThreeCommon5443D43580Rows0_24
import B51ThreeCommon5443D43580Rows1_0
import B51ThreeCommon5443D43580Rows1_8
import B51ThreeCommon5443D43580Rows2_0
import B51ThreeCommon5443D43580Rows2_8
import B51ThreeCommon5443D43580Rows2_16
import B51ThreeCommon5443D43580Rows2_24
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

theorem d43Checked0 : (d43N1Rep d43S0).all (d43Check d43S0)=true := by
  change ([[10,48,320,640],[10,80,288,640],[10,144,288,576],[10,272,160,576],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[34,72,272,640],[34,136,272,576],[34,264,80,640],[34,264,144,576],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,80,160]] : List (List Nat)).all (d43Check d43S0)=true
  simp only [List.all_cons,List.all_nil,d43Check_0_0,d43Check_0_1,d43Check_0_2,d43Check_0_3,d43Check_0_4,d43Check_0_5,d43Check_0_6,d43Check_0_7,d43Check_0_8,d43Check_0_9,d43Check_0_10,d43Check_0_11,d43Check_0_12,d43Check_0_13,d43Check_0_14,d43Check_0_15,d43Check_0_16,d43Check_0_17,d43Check_0_18,d43Check_0_19,d43Check_0_20,d43Check_0_21,d43Check_0_22,d43Check_0_23,d43Check_0_24,d43Check_0_25,d43Check_0_26,d43Check_0_27,d43Check_0_28,Bool.and_self]

theorem d43Checked1 : (d43N1Rep d43S1).all (d43Check d43S1)=true := by
  change ([[10,48,320,640],[10,144,288,576],[10,272,160,576],[10,272,544,192],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,264,544,192],[130,40,272,576],[130,72,272,544],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,72,528,160]] : List (List Nat)).all (d43Check d43S1)=true
  simp only [List.all_cons,List.all_nil,d43Check_1_0,d43Check_1_1,d43Check_1_2,d43Check_1_3,d43Check_1_4,d43Check_1_5,d43Check_1_6,d43Check_1_7,d43Check_1_8,d43Check_1_9,d43Check_1_10,d43Check_1_11,d43Check_1_12,d43Check_1_13,d43Check_1_14,Bool.and_self]

theorem d43Checked2 : (d43N1Rep d43S2).all (d43Check d43S2)=true := by
  change ([[10,48,192,768],[10,48,320,640],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,544,320],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[130,40,80,768],[130,40,528,320],[130,72,48,768],[130,72,528,288],[130,264,80,544],[130,520,80,288],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,80,544],[258,520,48,192],[258,520,80,160]] : List (List Nat)).all (d43Check d43S2)=true
  simp only [List.all_cons,List.all_nil,d43Check_2_0,d43Check_2_1,d43Check_2_2,d43Check_2_3,d43Check_2_4,d43Check_2_5,d43Check_2_6,d43Check_2_7,d43Check_2_8,d43Check_2_9,d43Check_2_10,d43Check_2_11,d43Check_2_12,d43Check_2_13,d43Check_2_14,d43Check_2_15,d43Check_2_16,d43Check_2_17,d43Check_2_18,d43Check_2_19,d43Check_2_20,d43Check_2_21,d43Check_2_22,d43Check_2_23,d43Check_2_24,d43Check_2_25,d43Check_2_26,d43Check_2_27,d43Check_2_28,d43Check_2_29,d43Check_2_30,Bool.and_self]
theorem d43Numeric {S N M A : List Nat}
    (hS : S=d43S0∨S=d43S1∨S=d43S2) (hN : N∈d43N1Rep S) (hM : M∈d43N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : pinRainbow A S N M=true := by
  have hh : (d43N1Rep S).all (d43Check S)=true := by
    rcases hS with rfl|rfl|rfl
    · exact d43Checked0
    · exact d43Checked1
    · exact d43Checked2
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simpa [hAM,hSMA,hNMA] using ht

#print axioms d43Hue_normalize
#print axioms d43_short_normalize
#print axioms d43_near_normalize
#print axioms d43Numeric
theorem d43Partition_0 : d43PairBudget d43S0=880 := by
  rw [←d43PairBudgetFast_eq]
  change (([[10,48,320,640],[10,80,288,640],[10,144,288,576],[10,272,160,576],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[34,72,272,640],[34,136,272,576],[34,264,80,640],[34,264,144,576],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,80,160]] : List (List Nat)).map (d43CaseBudgetFast d43S0)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d43CaseBudget_0_0,d43CaseBudget_0_1,d43CaseBudget_0_2,d43CaseBudget_0_3,d43CaseBudget_0_4,d43CaseBudget_0_5,d43CaseBudget_0_6,d43CaseBudget_0_7,d43CaseBudget_0_8,d43CaseBudget_0_9,d43CaseBudget_0_10,d43CaseBudget_0_11,d43CaseBudget_0_12,d43CaseBudget_0_13,d43CaseBudget_0_14,d43CaseBudget_0_15,d43CaseBudget_0_16,d43CaseBudget_0_17,d43CaseBudget_0_18,d43CaseBudget_0_19,d43CaseBudget_0_20,d43CaseBudget_0_21,d43CaseBudget_0_22,d43CaseBudget_0_23,d43CaseBudget_0_24,d43CaseBudget_0_25,d43CaseBudget_0_26,d43CaseBudget_0_27,d43CaseBudget_0_28] <;> decide +kernel
theorem d43Partition_1 : d43PairBudget d43S1=273 := by
  rw [←d43PairBudgetFast_eq]
  change (([[10,48,320,640],[10,144,288,576],[10,272,160,576],[10,272,544,192],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,264,544,192],[130,40,272,576],[130,72,272,544],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,72,528,160]] : List (List Nat)).map (d43CaseBudgetFast d43S1)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d43CaseBudget_1_0,d43CaseBudget_1_1,d43CaseBudget_1_2,d43CaseBudget_1_3,d43CaseBudget_1_4,d43CaseBudget_1_5,d43CaseBudget_1_6,d43CaseBudget_1_7,d43CaseBudget_1_8,d43CaseBudget_1_9,d43CaseBudget_1_10,d43CaseBudget_1_11,d43CaseBudget_1_12,d43CaseBudget_1_13,d43CaseBudget_1_14] <;> decide +kernel
theorem d43Partition_2 : d43PairBudget d43S2=995 := by
  rw [←d43PairBudgetFast_eq]
  change (([[10,48,192,768],[10,48,320,640],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,544,320],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[130,40,80,768],[130,40,528,320],[130,72,48,768],[130,72,528,288],[130,264,80,544],[130,520,80,288],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,80,544],[258,520,48,192],[258,520,80,160]] : List (List Nat)).map (d43CaseBudgetFast d43S2)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d43CaseBudget_2_0,d43CaseBudget_2_1,d43CaseBudget_2_2,d43CaseBudget_2_3,d43CaseBudget_2_4,d43CaseBudget_2_5,d43CaseBudget_2_6,d43CaseBudget_2_7,d43CaseBudget_2_8,d43CaseBudget_2_9,d43CaseBudget_2_10,d43CaseBudget_2_11,d43CaseBudget_2_12,d43CaseBudget_2_13,d43CaseBudget_2_14,d43CaseBudget_2_15,d43CaseBudget_2_16,d43CaseBudget_2_17,d43CaseBudget_2_18,d43CaseBudget_2_19,d43CaseBudget_2_20,d43CaseBudget_2_21,d43CaseBudget_2_22,d43CaseBudget_2_23,d43CaseBudget_2_24,d43CaseBudget_2_25,d43CaseBudget_2_26,d43CaseBudget_2_27,d43CaseBudget_2_28,d43CaseBudget_2_29,d43CaseBudget_2_30] <;> decide +kernel
theorem d43Partitions_checked :
    [(d43TaggedPartition d43S0).length,(d43TaggedPartition d43S1).length,(d43TaggedPartition d43S2).length]=[880,273,995] := by
  rw [d43TaggedPartition_length,d43TaggedPartition_length,d43TaggedPartition_length,
    d43Partition_0,d43Partition_1,d43Partition_2]
theorem d43Partitions_under_cap {S : List Nat} (hS : S=d43S0∨S=d43S1∨S=d43S2) :
    (d43TaggedPartition S).length≤1570 := by
  rcases hS with rfl|rfl|rfl
  · rw [d43TaggedPartition_length,d43Partition_0]; decide
  · rw [d43TaggedPartition_length,d43Partition_1]; decide
  · rw [d43TaggedPartition_length,d43Partition_2]; decide
#print axioms d43Partitions_checked
#print axioms d43Partitions_under_cap
end B51ThreeCommon
