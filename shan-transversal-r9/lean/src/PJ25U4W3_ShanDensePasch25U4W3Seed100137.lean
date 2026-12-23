import PJ25U4W3_ShanDensePasch25U4W3Core

namespace ShanDenseSemantics.PJ25U4W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def p25U4W3_100137Reps : List (List Mask) := [[3073,4609,8449],[3073,4609,8452],[3073,4609,8480],[3073,4612,8456]]
def p25U4W3_100137Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,7,3,2,6,5,4,1,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (1,[0,7,3,2,6,5,4,1,9,8,10,11,13,12]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[2,6,5,0,7,3,4,1,8,9,10,11,12,13]),
  (3,[2,6,5,0,7,3,4,1,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (3,[2,6,5,0,7,3,4,1,9,8,10,11,13,12]),
  (2,[5,4,3,2,1,0,7,6,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[2,1,0,5,4,3,7,6,10,9,8,13,12,11]),
  (1,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (0,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (2,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (1,[3,7,0,5,6,2,1,4,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (2,[2,6,5,0,7,3,4,1,8,9,10,11,12,13]),
  (3,[5,4,3,2,1,0,7,6,8,9,10,11,12,13]),
  (3,[2,1,0,5,4,3,7,6,10,8,9,12,13,11]),
  (1,[3,7,0,5,6,2,1,4,9,8,10,11,13,12]),
  (3,[5,4,3,2,1,0,7,6,8,10,9,12,11,13]),
  (1,[5,6,2,3,7,0,1,4,8,9,10,11,12,13]),
  (1,[0,7,3,2,6,5,4,1,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[2,6,5,0,7,3,4,1,9,8,10,11,13,12]),
  (3,[2,6,5,0,7,3,4,1,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (2,[2,6,5,0,7,3,4,1,9,8,10,11,13,12]),
  (3,[5,4,3,2,1,0,7,6,9,8,10,11,13,12]),
  (1,[2,6,5,0,7,3,4,1,9,10,8,13,11,12]),
  (2,[2,6,5,0,7,3,4,1,9,10,8,13,11,12]),
  (0,[2,6,5,0,7,3,4,1,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (3,[2,6,5,0,7,3,4,1,10,8,9,12,13,11]),
  (3,[5,4,3,2,1,0,7,6,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (1,[5,4,3,2,1,0,7,6,8,9,10,11,12,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[2,6,5,0,7,3,4,1,8,9,10,11,12,13]),
  (2,[5,4,3,2,1,0,7,6,9,8,10,11,13,12]),
  (3,[2,1,0,5,4,3,7,6,8,10,9,12,11,13]),
  (1,[3,7,0,5,6,2,1,4,8,9,10,11,12,13]),
  (3,[5,4,3,2,1,0,7,6,10,8,9,12,13,11]),
  (1,[5,6,2,3,7,0,1,4,9,8,10,11,13,12]),
  (3,[2,6,5,0,7,3,4,1,8,10,9,12,11,13]),
  (3,[5,4,3,2,1,0,7,6,10,9,8,13,12,11]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[5,4,3,2,1,0,7,6,9,8,10,11,13,12]),
  (2,[5,4,3,2,1,0,7,6,9,10,8,13,11,12]),
  (1,[5,6,2,3,7,0,1,4,9,10,8,13,11,12]),
  (1,[5,4,3,2,1,0,7,6,9,10,8,13,11,12]),
  (0,[5,4,3,2,1,0,7,6,8,9,10,11,12,13])
]
def p25U4W3_100137Bits : List Bool :=
  (p25F3Prefixes [100,137]).zipWith (p25F3SymCheck [100,137] p25U4W3_100137Reps) p25U4W3_100137Witness
theorem p25U4W3_100137PrefixCount : (p25F3Prefixes [100,137]).length = 64 := by decide +kernel
theorem p25U4W3_100137Len : (p25F3Prefixes [100,137]).length = p25U4W3_100137Witness.length := by decide +kernel
private theorem p25U4W3_100137Bound : p25U4W3_100137Bits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W3_100137Chunk0 : (p25U4W3_100137Bits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W3_100137Chunk1 : ((p25U4W3_100137Bits.drop 35).take 35).all id = true := by decide +kernel
theorem p25U4W3_100137Checked : p25U4W3_100137Bits.all id = true := by
  apply all_from_35_chunks p25U4W3_100137Bits 2 p25U4W3_100137Bound
  intro j hj
  have h : j=0 ∨ j=1 := by omega
  rcases h with rfl | rfl
  · exact p25U4W3_100137Chunk0
  · exact p25U4W3_100137Chunk1

theorem p25U4W3InCensus : (4,3,14) ∈ paschDegreeProfiles 25 := by decide +kernel

/-- Capacity alone rules out two of the four transported F prefixes.
    This choice uses only actual F triples; no A slot is prescribed. -/
theorem PaschCompletion.p25U4W3Seed100137Capacity {H E : List Mask}
    (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) :
    ∃ Q, (Q = [3073,4609,8452] ∨ Q = [3073,4612,8456]) ∧ ∃ H' E' : List Mask,
      PaschCompletion H' [100,137] E' ∧ Q ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 3 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 14 := by
  obtain ⟨R,hR,H',E',hN,hS,hw',hv'⟩ :=
    h.p25F3_CanonicalActual hw hv p25U4W3_100137Len p25U4W3_100137Checked
  simp only [p25U4W3_100137Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have hBad {Q : List Mask} (hs : Q ⊆ E') (hn : Q.Nodup)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (hCap : p24U5ACap [100,137] Q < 14) : False := by
    have ht := (hN.p24U5_prefix hn hs).2
    rw [hv',hA,Nat.sub_zero] at ht
    exact (Nat.not_le_of_lt hCap) ht
  rcases hR with rfl|rfl|rfl|rfl
  · exact False.elim (hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact ⟨_,Or.inl rfl,_,_,hN,hS,hw',hv'⟩
  · exact False.elim (hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact ⟨_,Or.inr rfl,_,_,hN,hS,hw',hv'⟩

#print axioms p25U4W3InCensus
#print axioms p25U4W3_100137PrefixCount
#print axioms p25U4W3_100137Checked
#print axioms PaschCompletion.p25U4W3Seed100137Capacity
end ShanDenseSemantics.PJ25U4W3

namespace ShanDenseSemantics.PJ25U4W3
open ShanDenseSearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2500000 in
theorem p25U4W3_100137_suffix_3073_4609_8452 :
    let old := p24U5Old [100,137] [3073,4609,8452]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100137_suffix_3073_4609_8452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2500000 in
theorem p25U4W3_100137_suffix_3073_4612_8456 :
    let old := p24U5Old [100,137] [3073,4612,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100137_suffix_3073_4612_8456

theorem PaschCompletion.no25U4W3Seed100137 {H E : List Mask}
    (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  obtain ⟨Q,hQ,H',E',hN,hS,hw',hv'⟩ := h.p25U4W3Seed100137Capacity hw hv
  have finish {Z : List Mask} (hSub : Z ⊆ E') (hNodup : Z.Nodup)
      (hF : Z.countP (fun t => hasTwoOn paschF t == true) = 3)
      (hA : Z.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [100,137] Z) (slotFamily (p24U5Old [100,137] Z) paschA paschF) 0 14 = false) : False := by
    have hr := (hN.p24U5_prefix hNodup hSub).1
    rw [hw',hv',hF,hA] at hr
    exact Bool.noConfusion (hr.symm.trans bad)
  rcases hQ with rfl | rfl
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100137_suffix_3073_4609_8452
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100137_suffix_3073_4612_8456

#print axioms PaschCompletion.no25U4W3Seed100137
end ShanDenseSemantics.PJ25U4W3
