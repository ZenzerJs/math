import B51ThreeCommon5443D43517Rows0_0
import B51ThreeCommon5443D43517Rows0_8
import B51ThreeCommon5443D43517Rows0_16
import B51ThreeCommon5443D43517Rows0_24
import B51ThreeCommon5443D43517Rows1_0
import B51ThreeCommon5443D43517Rows1_8
import B51ThreeCommon5443D43517Rows1_16
import B51ThreeCommon5443D43517Rows1_24
import B51ThreeCommon5443D43517Rows2_0
import B51ThreeCommon5443D43517Rows2_8
import B51ThreeCommon5443D43517Rows2_16
import B51ThreeCommon5443D43517Rows2_24
import B51ThreeCommon5443D43517Rows3_0
import B51ThreeCommon5443D43517Rows3_8
import B51ThreeCommon5443D43517Rows3_16
import B51ThreeCommon5443D43517Rows3_24
import B51ThreeCommon5443D43517Rows3_32
import B51ThreeCommon5443D43517Rows3_40
import B51ThreeCommon5443D43517Rows3_48
import B51ThreeCommon5443D43517Rows3_56
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

theorem d17Checked0 : (d17N1Rep d17S0).all (d17Check d17S0)=true := by
  change ([[10,48,320,640],[10,80,288,640],[10,144,288,576],[10,272,160,576],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[34,72,272,640],[34,136,272,576],[34,264,80,640],[34,264,144,576],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,80,160]] : List (List Nat)).all (d17Check d17S0)=true
  simp only [List.all_cons,List.all_nil,d17Check_0_0,d17Check_0_1,d17Check_0_2,d17Check_0_3,d17Check_0_4,d17Check_0_5,d17Check_0_6,d17Check_0_7,d17Check_0_8,d17Check_0_9,d17Check_0_10,d17Check_0_11,d17Check_0_12,d17Check_0_13,d17Check_0_14,d17Check_0_15,d17Check_0_16,d17Check_0_17,d17Check_0_18,d17Check_0_19,d17Check_0_20,d17Check_0_21,d17Check_0_22,d17Check_0_23,d17Check_0_24,d17Check_0_25,d17Check_0_26,d17Check_0_27,d17Check_0_28,Bool.and_self]

theorem d17Checked1 : (d17N1Rep d17S1).all (d17Check d17S1)=true := by
  change ([[10,48,320,640],[10,80,288,640],[10,272,160,576],[10,272,544,192],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,264,544,192],[34,72,272,640],[34,136,272,576],[34,264,80,640],[34,264,528,192],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160]] : List (List Nat)).all (d17Check d17S1)=true
  simp only [List.all_cons,List.all_nil,d17Check_1_0,d17Check_1_1,d17Check_1_2,d17Check_1_3,d17Check_1_4,d17Check_1_5,d17Check_1_6,d17Check_1_7,d17Check_1_8,d17Check_1_9,d17Check_1_10,d17Check_1_11,d17Check_1_12,d17Check_1_13,d17Check_1_14,d17Check_1_15,d17Check_1_16,d17Check_1_17,d17Check_1_18,d17Check_1_19,d17Check_1_20,d17Check_1_21,d17Check_1_22,d17Check_1_23,d17Check_1_24,d17Check_1_25,d17Check_1_26,d17Check_1_27,d17Check_1_28,Bool.and_self]

theorem d17Checked2 : (d17N1Rep d17S2).all (d17Check d17S2)=true := by
  change ([[10,48,320,640],[10,144,288,576],[10,272,160,576],[10,272,544,192],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,264,544,192],[34,72,272,640],[34,136,272,576],[34,264,144,576],[34,264,528,192],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,520,48,192]] : List (List Nat)).all (d17Check d17S2)=true
  simp only [List.all_cons,List.all_nil,d17Check_2_0,d17Check_2_1,d17Check_2_2,d17Check_2_3,d17Check_2_4,d17Check_2_5,d17Check_2_6,d17Check_2_7,d17Check_2_8,d17Check_2_9,d17Check_2_10,d17Check_2_11,d17Check_2_12,d17Check_2_13,d17Check_2_14,d17Check_2_15,d17Check_2_16,d17Check_2_17,d17Check_2_18,d17Check_2_19,d17Check_2_20,d17Check_2_21,d17Check_2_22,d17Check_2_23,d17Check_2_24,d17Check_2_25,d17Check_2_26,d17Check_2_27,Bool.and_self]

theorem d17Checked3 : (d17N1Rep d17S3).all (d17Check d17S3)=true := by
  change ([[10,48,192,768],[10,48,320,640],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,544,320],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,528,384],[34,136,80,768],[34,136,528,320],[34,264,80,640],[34,264,528,192],[34,520,80,384],[34,520,144,320],[66,40,144,768],[66,40,528,384],[66,136,48,768],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[130,40,80,768],[130,40,528,320],[130,72,48,768],[130,72,528,288],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,72,48,384],[514,72,144,288],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]] : List (List Nat)).all (d17Check d17S3)=true
  simp only [List.all_cons,List.all_nil,d17Check_3_0,d17Check_3_1,d17Check_3_2,d17Check_3_3,d17Check_3_4,d17Check_3_5,d17Check_3_6,d17Check_3_7,d17Check_3_8,d17Check_3_9,d17Check_3_10,d17Check_3_11,d17Check_3_12,d17Check_3_13,d17Check_3_14,d17Check_3_15,d17Check_3_16,d17Check_3_17,d17Check_3_18,d17Check_3_19,d17Check_3_20,d17Check_3_21,d17Check_3_22,d17Check_3_23,d17Check_3_24,d17Check_3_25,d17Check_3_26,d17Check_3_27,d17Check_3_28,d17Check_3_29,d17Check_3_30,d17Check_3_31,d17Check_3_32,d17Check_3_33,d17Check_3_34,d17Check_3_35,d17Check_3_36,d17Check_3_37,d17Check_3_38,d17Check_3_39,d17Check_3_40,d17Check_3_41,d17Check_3_42,d17Check_3_43,d17Check_3_44,d17Check_3_45,d17Check_3_46,d17Check_3_47,d17Check_3_48,d17Check_3_49,d17Check_3_50,d17Check_3_51,d17Check_3_52,d17Check_3_53,d17Check_3_54,d17Check_3_55,d17Check_3_56,Bool.and_self]
theorem d17Numeric {S N M A : List Nat}
    (hS : S=d17S0∨S=d17S1∨S=d17S2∨S=d17S3) (hN : N∈d17N1Rep S) (hM : M∈d17N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : pinRainbow A S N M=true := by
  have hh : (d17N1Rep S).all (d17Check S)=true := by
    rcases hS with rfl|rfl|rfl|rfl
    · exact d17Checked0
    · exact d17Checked1
    · exact d17Checked2
    · exact d17Checked3
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simpa [hAM,hSMA,hNMA] using ht

#print axioms d17Hue_normalize
#print axioms d17_short_normalize
#print axioms d17_near_normalize
#print axioms d17Numeric
theorem d17Partition_00 : (d17TaggedPartition d17S0 d17Block00).length=702 := by
  rw [d17TaggedPartition_length]
  change (([[10,48,320,640],[10,80,288,640],[10,144,288,576],[10,272,160,576],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[34,72,272,640],[34,136,272,576],[34,264,80,640],[34,264,144,576],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,144,576],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,80,160]] : List (List Nat)).map (d17CaseBudgetFast d17S0)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d17CaseBudget_0_0,d17CaseBudget_0_1,d17CaseBudget_0_2,d17CaseBudget_0_3,d17CaseBudget_0_4,d17CaseBudget_0_5,d17CaseBudget_0_6,d17CaseBudget_0_7,d17CaseBudget_0_8,d17CaseBudget_0_9,d17CaseBudget_0_10,d17CaseBudget_0_11,d17CaseBudget_0_12,d17CaseBudget_0_13,d17CaseBudget_0_14,d17CaseBudget_0_15,d17CaseBudget_0_16,d17CaseBudget_0_17,d17CaseBudget_0_18,d17CaseBudget_0_19,d17CaseBudget_0_20,d17CaseBudget_0_21,d17CaseBudget_0_22,d17CaseBudget_0_23,d17CaseBudget_0_24,d17CaseBudget_0_25,d17CaseBudget_0_26,d17CaseBudget_0_27,d17CaseBudget_0_28] <;> decide +kernel
theorem d17Partition_10 : (d17TaggedPartition d17S1 d17Block10).length=607 := by
  rw [d17TaggedPartition_length]
  change (([[10,48,320,640],[10,80,288,640],[10,272,160,576],[10,272,544,192],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,264,544,192],[34,72,272,640],[34,136,272,576],[34,264,80,640],[34,264,528,192],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[130,264,80,544],[258,40,80,640],[258,40,528,192],[258,72,48,640],[258,72,528,160],[258,136,48,576],[258,136,80,544],[258,520,48,192],[258,520,80,160]] : List (List Nat)).map (d17CaseBudgetFast d17S1)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d17CaseBudget_1_0,d17CaseBudget_1_1,d17CaseBudget_1_2,d17CaseBudget_1_3,d17CaseBudget_1_4,d17CaseBudget_1_5,d17CaseBudget_1_6,d17CaseBudget_1_7,d17CaseBudget_1_8,d17CaseBudget_1_9,d17CaseBudget_1_10,d17CaseBudget_1_11,d17CaseBudget_1_12,d17CaseBudget_1_13,d17CaseBudget_1_14,d17CaseBudget_1_15,d17CaseBudget_1_16,d17CaseBudget_1_17,d17CaseBudget_1_18,d17CaseBudget_1_19,d17CaseBudget_1_20,d17CaseBudget_1_21,d17CaseBudget_1_22,d17CaseBudget_1_23,d17CaseBudget_1_24,d17CaseBudget_1_25,d17CaseBudget_1_26,d17CaseBudget_1_27,d17CaseBudget_1_28] <;> decide +kernel
theorem d17Partition_20 : (d17TaggedPartition d17S2 d17Block20).length=502 := by
  rw [d17TaggedPartition_length]
  change (([[10,48,320,640],[10,144,288,576],[10,272,160,576],[10,272,544,192],[18,40,320,640],[18,72,288,640],[18,136,288,576],[18,264,160,576],[18,264,544,192],[34,72,272,640],[34,136,272,576],[34,264,144,576],[34,264,528,192],[66,40,272,640],[66,136,272,544],[66,264,48,640],[66,264,144,544],[66,264,528,160],[130,40,272,576],[130,72,272,544],[130,264,48,576],[258,40,144,576],[258,40,528,192],[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,48,576],[258,520,48,192]] : List (List Nat)).map (d17CaseBudgetFast d17S2)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d17CaseBudget_2_0,d17CaseBudget_2_1,d17CaseBudget_2_2,d17CaseBudget_2_3,d17CaseBudget_2_4,d17CaseBudget_2_5,d17CaseBudget_2_6,d17CaseBudget_2_7,d17CaseBudget_2_8,d17CaseBudget_2_9,d17CaseBudget_2_10,d17CaseBudget_2_11,d17CaseBudget_2_12,d17CaseBudget_2_13,d17CaseBudget_2_14,d17CaseBudget_2_15,d17CaseBudget_2_16,d17CaseBudget_2_17,d17CaseBudget_2_18,d17CaseBudget_2_19,d17CaseBudget_2_20,d17CaseBudget_2_21,d17CaseBudget_2_22,d17CaseBudget_2_23,d17CaseBudget_2_24,d17CaseBudget_2_25,d17CaseBudget_2_26,d17CaseBudget_2_27] <;> decide +kernel
theorem d17Partition_30 : (d17TaggedPartition d17S3 d17Block30).length=1107 := by
  rw [d17TaggedPartition_length]
  change (([[10,48,192,768],[10,48,320,640],[10,80,160,768],[10,80,288,640],[10,80,544,384],[10,144,544,320],[10,528,160,320],[10,528,288,192],[18,40,192,768],[18,40,320,640],[18,72,160,768],[18,72,288,640],[18,72,544,384],[18,136,544,320],[18,264,544,192],[18,520,160,320],[18,520,288,192],[34,72,144,768],[34,72,528,384],[34,136,80,768],[34,136,528,320],[34,264,80,640],[34,264,528,192],[34,520,80,384],[34,520,144,320],[66,40,144,768],[66,40,528,384],[66,136,48,768],[66,136,528,288],[66,264,48,640],[66,264,144,544],[66,264,528,160],[66,520,48,384],[66,520,144,288],[130,40,80,768],[130,40,528,320],[130,72,48,768],[130,72,528,288],[130,264,80,544],[130,520,48,320],[130,520,80,288],[258,40,80,640],[258,40,528,192]] : List (List Nat)).map (d17CaseBudgetFast d17S3)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d17CaseBudget_3_0,d17CaseBudget_3_1,d17CaseBudget_3_2,d17CaseBudget_3_3,d17CaseBudget_3_4,d17CaseBudget_3_5,d17CaseBudget_3_6,d17CaseBudget_3_7,d17CaseBudget_3_8,d17CaseBudget_3_9,d17CaseBudget_3_10,d17CaseBudget_3_11,d17CaseBudget_3_12,d17CaseBudget_3_13,d17CaseBudget_3_14,d17CaseBudget_3_15,d17CaseBudget_3_16,d17CaseBudget_3_17,d17CaseBudget_3_18,d17CaseBudget_3_19,d17CaseBudget_3_20,d17CaseBudget_3_21,d17CaseBudget_3_22,d17CaseBudget_3_23,d17CaseBudget_3_24,d17CaseBudget_3_25,d17CaseBudget_3_26,d17CaseBudget_3_27,d17CaseBudget_3_28,d17CaseBudget_3_29,d17CaseBudget_3_30,d17CaseBudget_3_31,d17CaseBudget_3_32,d17CaseBudget_3_33,d17CaseBudget_3_34,d17CaseBudget_3_35,d17CaseBudget_3_36,d17CaseBudget_3_37,d17CaseBudget_3_38,d17CaseBudget_3_39,d17CaseBudget_3_40,d17CaseBudget_3_41,d17CaseBudget_3_42] <;> decide +kernel
theorem d17Partition_31 : (d17TaggedPartition d17S3 d17Block31).length=1260 := by
  rw [d17TaggedPartition_length]
  change (([[258,72,48,640],[258,72,144,544],[258,72,528,160],[258,136,80,544],[258,520,48,192],[258,520,80,160],[514,40,80,384],[514,40,144,320],[514,72,48,384],[514,72,144,288],[514,136,48,320],[514,136,80,288],[514,264,48,192],[514,264,80,160]] : List (List Nat)).map (d17CaseBudgetFast d17S3)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d17CaseBudget_3_43,d17CaseBudget_3_44,d17CaseBudget_3_45,d17CaseBudget_3_46,d17CaseBudget_3_47,d17CaseBudget_3_48,d17CaseBudget_3_49,d17CaseBudget_3_50,d17CaseBudget_3_51,d17CaseBudget_3_52,d17CaseBudget_3_53,d17CaseBudget_3_54,d17CaseBudget_3_55,d17CaseBudget_3_56] <;> decide +kernel
theorem d17Partitions_checked :
  (d17Blocks.map (fun q=>(d17TaggedPartition q.1 q.2).length))=[702,607,502,1107,1260] := by
  simp only [d17Blocks,List.map_cons,List.map_nil,d17Partition_00,d17Partition_10,d17Partition_20,d17Partition_30,d17Partition_31]
theorem d17Partitions_under_cap {S : List Nat} {Ns : List (List Nat)} (h : (S,Ns)∈d17Blocks) :
    (d17TaggedPartition S Ns).length≤1570 := by
  have hm : (d17TaggedPartition S Ns).length∈d17Blocks.map (fun q=>(d17TaggedPartition q.1 q.2).length) :=
    List.mem_map.mpr ⟨(S,Ns),h,rfl⟩
  rw [d17Partitions_checked] at hm
  exact (by decide +kernel : ∀ n∈([702,607,502,1107,1260] : List Nat), n≤1570) _ hm
#print axioms d17Partitions_checked
#print axioms d17Partitions_under_cap
end B51ThreeCommon
