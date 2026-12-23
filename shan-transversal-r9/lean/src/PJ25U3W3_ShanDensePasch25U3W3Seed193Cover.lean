import PJ25U3W3_ShanDensePasch25U3W3Seed193Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def p25U3W3_193Reps : List (List Mask) := [[3073,4609,8449],[3073,4609,8456],[3073,4616,8456],[3073,4616,8464],[3080,4616,8456],[3080,4616,8464],[3080,4624,8480]]
def p25U3W3_193Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,4,5,3,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,5,4,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,5,3,4,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,4,5,3,6,7,9,8,10,11,13,12]),
  (3,[0,1,2,3,5,4,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,5,3,4,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,4,5,3,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,5,4,6,7,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,3,5,4,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,5,4,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,5,4,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,5,3,4,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,5,3,4,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,5,3,4,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,5,3,4,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,5,4,3,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (3,[0,1,2,3,5,4,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,5,3,4,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,4,5,3,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,5,4,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,4,5,3,6,7,9,8,10,11,13,12]),
  (3,[0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,5,3,4,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,5,4,3,6,7,9,8,10,11,13,12]),
  (2,[0,1,2,4,5,3,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,4,5,3,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,5,4,3,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,4,5,3,6,7,8,9,10,11,12,13])
]
def p25U3W3_193Bits : List Bool :=
  (p25F3Prefixes [193]).zipWith (p25F3SymCheck [193] p25U3W3_193Reps) p25U3W3_193Witness
theorem p25U3W3_193PrefixCount : (p25F3Prefixes [193]).length = 64 := by decide +kernel
theorem p25U3W3_193Len : (p25F3Prefixes [193]).length = p25U3W3_193Witness.length := by decide +kernel
private theorem p25U3W3_193Bound : p25U3W3_193Bits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U3W3_193Chunk0 : (p25U3W3_193Bits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U3W3_193Chunk1 : ((p25U3W3_193Bits.drop 35).take 35).all id = true := by decide +kernel
theorem p25U3W3_193Checked : p25U3W3_193Bits.all id = true := by
  apply all_from_35_chunks p25U3W3_193Bits 2 p25U3W3_193Bound
  intro j hj
  have h : j=0 ∨ j=1 := by omega
  rcases h with rfl | rfl
  · exact p25U3W3_193Chunk0
  · exact p25U3W3_193Chunk1


def p25U3W3_193Survivors : List (List Mask) := [[3073,4609,8449],[3073,4609,8456],[3073,4616,8456],[3073,4616,8464],[3080,4616,8464]]

theorem p25U3W3InCensus : (3,3,15) ∈ paschDegreeProfiles 25 := by decide +kernel

theorem p25U3W3_193SurvivorCapacities : p25U3W3_193Survivors.map (p24U5ACap [193]) = [16,18,18,19,19] :=
  by decide +kernel

/-- Checked three-F prefix and capacity reduction for one pure-A seed only. -/
theorem PaschCompletion.p25U3W3Seed193Capacity {H E : List Mask}
    (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) :
    ∃ Q ∈ p25U3W3_193Survivors, ∃ H' E' : List Mask,
      PaschCompletion H' [193] E' ∧ Q ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 3 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 15 := by
  obtain ⟨R,hR,H',E',hN,hS,hw',hv'⟩ :=
    h.p25F3_CanonicalActual hw hv p25U3W3_193Len p25U3W3_193Checked
  simp only [p25U3W3_193Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have hBad {Q : List Mask} (hs : Q ⊆ E') (hn : Q.Nodup)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (hCap : p24U5ACap [193] Q < 15) : False := by
    have ht := (hN.p24U5_prefix hn hs).2
    rw [hv',hA,Nat.sub_zero] at ht
    exact (Nat.not_le_of_lt hCap) ht
  have incoherent {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (bad : seedOK 4 (p24U5Old [193] Q) = false) : False := by
    have hp := hN.2.2.2.2.2.2.1
    obtain ⟨hn,_,hsep⟩ := List.nodup_append.mp (hp.symm.nodup hN.1)
    have hnQ : (p24U5Old [193] Q).Nodup :=
      List.nodup_append.mpr ⟨hn,hNodup,fun a ha b hb => hsep a ha b (hSub hb)⟩
    have hAll : ∀ t ∈ p24U5Old [193] Q, t ∈ H' := by
      intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hp.mem_iff.mp (List.mem_append_left _ ht)
      · exact hp.mem_iff.mp (List.mem_append_right _ (hSub ht))
    have coh := coherent_of_semantics hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1
    have ht := seedOK_of_coherent coh hAll hnQ
    exact Bool.noConfusion (ht.symm.trans bad)
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[3073,4609,8449],by decide +kernel,_,_,hN,hS,hw',hv'⟩
  · exact ⟨[3073,4609,8456],by decide +kernel,_,_,hN,hS,hw',hv'⟩
  · exact ⟨[3073,4616,8456],by decide +kernel,_,_,hN,hS,hw',hv'⟩
  · exact ⟨[3073,4616,8464],by decide +kernel,_,_,hN,hS,hw',hv'⟩
  · exact False.elim (hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact ⟨[3080,4616,8464],by decide +kernel,_,_,hN,hS,hw',hv'⟩
  · exact False.elim (incoherent hS (by decide +kernel) (by decide +kernel))

#print axioms p25U3W3InCensus
#print axioms p25U3W3_193PrefixCount
#print axioms p25U3W3_193Checked
#print axioms p25U3W3_193SurvivorCapacities
#print axioms PaschCompletion.p25U3W3Seed193Capacity
end ShanDenseSemantics.PJ25U3W3
