import B51ThreeCommon5443D461765Rows0_0
import B51ThreeCommon5443D461765Rows0_8
import B51ThreeCommon5443D461765Rows0_16
import B51ThreeCommon5443D461765Rows1_0
import B51ThreeCommon5443D461765Rows1_8
import B51ThreeCommon5443D461765Rows1_16
import B51ThreeCommon5443D461765Rows1_24
import B51ThreeCommon5443D461765Rows1_32
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 13000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

theorem d46Checked0 : (d46N1Rep d46S0).all (d46Check d46S0)=true := by
  change ([[10,36,320,640],[10,68,288,640],[10,132,288,576],[10,260,160,576],[10,260,544,192],[34,68,264,640],[34,132,264,576],[34,260,72,640],[34,260,136,576],[34,260,520,192],[66,132,264,544],[66,260,40,640],[66,260,136,544],[66,260,520,160],[130,260,40,576],[130,260,72,544],[258,516,40,192],[258,516,72,160]] : List (List Nat)).all (d46Check d46S0)=true
  simp only [List.all_cons,List.all_nil,d46Check_0_0,d46Check_0_1,d46Check_0_2,d46Check_0_3,d46Check_0_4,d46Check_0_5,d46Check_0_6,d46Check_0_7,d46Check_0_8,d46Check_0_9,d46Check_0_10,d46Check_0_11,d46Check_0_12,d46Check_0_13,d46Check_0_14,d46Check_0_15,d46Check_0_16,d46Check_0_17,Bool.and_self]

theorem d46Checked1 : (d46N1Rep d46S1).all (d46Check d46S1)=true := by
  change ([[10,36,192,768],[10,36,320,640],[10,68,160,768],[10,68,288,640],[10,68,544,384],[10,132,544,320],[10,260,544,192],[10,516,160,320],[10,516,288,192],[34,68,136,768],[34,68,264,640],[34,68,520,384],[34,132,72,768],[34,132,520,320],[34,260,72,640],[34,260,520,192],[34,516,72,384],[34,516,136,320],[34,516,264,192],[66,132,40,768],[66,132,264,544],[66,132,520,288],[66,260,40,640],[66,260,136,544],[66,260,520,160],[66,516,40,384],[66,516,136,288],[66,516,264,160],[130,260,72,544],[130,516,40,320],[130,516,72,288],[258,516,40,192],[258,516,72,160]] : List (List Nat)).all (d46Check d46S1)=true
  simp only [List.all_cons,List.all_nil,d46Check_1_0,d46Check_1_1,d46Check_1_2,d46Check_1_3,d46Check_1_4,d46Check_1_5,d46Check_1_6,d46Check_1_7,d46Check_1_8,d46Check_1_9,d46Check_1_10,d46Check_1_11,d46Check_1_12,d46Check_1_13,d46Check_1_14,d46Check_1_15,d46Check_1_16,d46Check_1_17,d46Check_1_18,d46Check_1_19,d46Check_1_20,d46Check_1_21,d46Check_1_22,d46Check_1_23,d46Check_1_24,d46Check_1_25,d46Check_1_26,d46Check_1_27,d46Check_1_28,d46Check_1_29,d46Check_1_30,d46Check_1_31,d46Check_1_32,Bool.and_self]
theorem d46Numeric {S N M A : List Nat}
    (hS : S=d46S0∨S=d46S1) (hN : N∈d46N1Rep S) (hM : M∈d46N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : pinRainbow A S N M=true := by
  have hh : (d46N1Rep S).all (d46Check S)=true := by
    rcases hS with rfl|rfl
    · exact d46Checked0
    · exact d46Checked1
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simpa [hAM,hSMA,hNMA] using ht

#print axioms d46Hue_normalize
#print axioms d46_short_normalize
#print axioms d46_near_normalize
#print axioms d46Numeric
theorem d46Partition_00 : (d46TaggedPartition d46S0 d46Block00).length=991 := by
  rw [d46TaggedPartition_length]
  change (([[10,36,320,640],[10,68,288,640],[10,132,288,576],[10,260,160,576],[10,260,544,192],[34,68,264,640],[34,132,264,576],[34,260,72,640],[34,260,136,576],[34,260,520,192],[66,132,264,544],[66,260,40,640],[66,260,136,544]] : List (List Nat)).map (d46CaseBudgetFast d46S0)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d46CaseBudget_0_0,d46CaseBudget_0_1,d46CaseBudget_0_2,d46CaseBudget_0_3,d46CaseBudget_0_4,d46CaseBudget_0_5,d46CaseBudget_0_6,d46CaseBudget_0_7,d46CaseBudget_0_8,d46CaseBudget_0_9,d46CaseBudget_0_10,d46CaseBudget_0_11,d46CaseBudget_0_12] <;> decide +kernel
theorem d46Partition_01 : (d46TaggedPartition d46S0 d46Block01).length=1016 := by
  rw [d46TaggedPartition_length]
  change (([[66,260,520,160],[130,260,40,576],[130,260,72,544],[258,516,40,192],[258,516,72,160]] : List (List Nat)).map (d46CaseBudgetFast d46S0)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d46CaseBudget_0_13,d46CaseBudget_0_14,d46CaseBudget_0_15,d46CaseBudget_0_16,d46CaseBudget_0_17] <;> decide +kernel
theorem d46Partition_10 : (d46TaggedPartition d46S1 d46Block10).length=1263 := by
  rw [d46TaggedPartition_length]
  change (([[10,36,192,768],[10,36,320,640],[10,68,160,768],[10,68,288,640],[10,68,544,384],[10,132,544,320],[10,260,544,192],[10,516,160,320],[10,516,288,192],[34,68,136,768],[34,68,264,640],[34,68,520,384],[34,132,72,768],[34,132,520,320],[34,260,72,640],[34,260,520,192]] : List (List Nat)).map (d46CaseBudgetFast d46S1)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d46CaseBudget_1_0,d46CaseBudget_1_1,d46CaseBudget_1_2,d46CaseBudget_1_3,d46CaseBudget_1_4,d46CaseBudget_1_5,d46CaseBudget_1_6,d46CaseBudget_1_7,d46CaseBudget_1_8,d46CaseBudget_1_9,d46CaseBudget_1_10,d46CaseBudget_1_11,d46CaseBudget_1_12,d46CaseBudget_1_13,d46CaseBudget_1_14,d46CaseBudget_1_15] <;> decide +kernel
theorem d46Partition_11 : (d46TaggedPartition d46S1 d46Block11).length=1080 := by
  rw [d46TaggedPartition_length]
  change (([[34,516,72,384],[34,516,136,320],[34,516,264,192],[66,132,40,768],[66,132,264,544],[66,132,520,288],[66,260,40,640],[66,260,136,544],[66,260,520,160],[66,516,40,384],[66,516,136,288],[66,516,264,160],[130,260,72,544],[130,516,40,320],[130,516,72,288],[258,516,40,192],[258,516,72,160]] : List (List Nat)).map (d46CaseBudgetFast d46S1)).sum=_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d46CaseBudget_1_16,d46CaseBudget_1_17,d46CaseBudget_1_18,d46CaseBudget_1_19,d46CaseBudget_1_20,d46CaseBudget_1_21,d46CaseBudget_1_22,d46CaseBudget_1_23,d46CaseBudget_1_24,d46CaseBudget_1_25,d46CaseBudget_1_26,d46CaseBudget_1_27,d46CaseBudget_1_28,d46CaseBudget_1_29,d46CaseBudget_1_30,d46CaseBudget_1_31,d46CaseBudget_1_32] <;> decide +kernel
theorem d46Partitions_checked :
  (d46Blocks.map (fun q=>(d46TaggedPartition q.1 q.2).length))=[991,1016,1263,1080] := by
  simp only [d46Blocks,List.map_cons,List.map_nil,d46Partition_00,d46Partition_01,d46Partition_10,d46Partition_11]
theorem d46Partitions_under_cap {S : List Nat} {Ns : List (List Nat)} (h : (S,Ns)∈d46Blocks) :
    (d46TaggedPartition S Ns).length≤1570 := by
  have hm : (d46TaggedPartition S Ns).length∈d46Blocks.map (fun q=>(d46TaggedPartition q.1 q.2).length) :=
    List.mem_map.mpr ⟨(S,Ns),h,rfl⟩
  rw [d46Partitions_checked] at hm
  exact (by decide +kernel : ∀ n∈([991,1016,1263,1080] : List Nat), n≤1570) _ hm
#print axioms d46Partitions_checked
#print axioms d46Partitions_under_cap
end B51ThreeCommon
