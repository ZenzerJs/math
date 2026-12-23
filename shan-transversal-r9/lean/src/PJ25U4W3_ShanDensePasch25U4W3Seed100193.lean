import PJ25U4W3_ShanDensePasch25U4W3Core

namespace ShanDenseSemantics.PJ25U4W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def p25U4W3_100193Reps : List (List Mask) := [[3073,4609,8449],[3073,4609,8456],[3073,4609,8480],[3073,4616,8456],[3073,4616,8464],[3073,4616,8480],[3073,4640,8480],[3080,4616,8456],[3080,4616,8464],[3080,4616,8480],[3080,4624,8480],[3080,4640,8480],[3104,4640,8480]]
def p25U4W3_100193Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,4,3,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (6,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (8,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (8,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (10,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (10,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (11,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (10,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (10,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[0,1,2,4,3,5,6,7,9,8,10,11,13,12]),
  (11,[0,1,2,4,3,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (6,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (10,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (11,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (10,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (11,[0,1,2,4,3,5,6,7,8,10,9,12,11,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (11,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (11,[0,1,2,4,3,5,6,7,8,9,10,11,12,13]),
  (12,[0,1,2,3,4,5,6,7,8,9,10,11,12,13])
]
def p25U4W3_100193Bits : List Bool :=
  (p25F3Prefixes [100,193]).zipWith (p25F3SymCheck [100,193] p25U4W3_100193Reps) p25U4W3_100193Witness
theorem p25U4W3_100193PrefixCount : (p25F3Prefixes [100,193]).length = 64 := by decide +kernel
theorem p25U4W3_100193Len : (p25F3Prefixes [100,193]).length = p25U4W3_100193Witness.length := by decide +kernel
private theorem p25U4W3_100193Bound : p25U4W3_100193Bits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W3_100193Chunk0 : (p25U4W3_100193Bits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W3_100193Chunk1 : ((p25U4W3_100193Bits.drop 35).take 35).all id = true := by decide +kernel
theorem p25U4W3_100193Checked : p25U4W3_100193Bits.all id = true := by
  apply all_from_35_chunks p25U4W3_100193Bits 2 p25U4W3_100193Bound
  intro j hj
  have h : j=0 ∨ j=1 := by omega
  rcases h with rfl | rfl
  · exact p25U4W3_100193Chunk0
  · exact p25U4W3_100193Chunk1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3073_4609_8456 :
    let old := p24U5Old [100,193] [3073,4609,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3073_4609_8456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3073_4609_8480 :
    let old := p24U5Old [100,193] [3073,4609,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3073_4609_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3073_4616_8456 :
    let old := p24U5Old [100,193] [3073,4616,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3073_4616_8456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3073_4616_8480 :
    let old := p24U5Old [100,193] [3073,4616,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3073_4616_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3073_4640_8480 :
    let old := p24U5Old [100,193] [3073,4640,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3073_4640_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3080_4616_8464 :
    let old := p24U5Old [100,193] [3080,4616,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3080_4616_8464

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3080_4616_8480 :
    let old := p24U5Old [100,193] [3080,4616,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3080_4616_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3900000 in
theorem p25U4W3_100193_suffix_3080_4640_8480 :
    let old := p24U5Old [100,193] [3080,4640,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_100193_suffix_3080_4640_8480
/-- Actual (25,4,3,14) exclusion for the fixed seed [100,193]. -/
theorem PaschCompletion.no25U4W3Seed100193 {H E : List Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  obtain ⟨R,hR,H',E',hN,hS,hw',hv'⟩ :=
    h.p25F3_CanonicalActual hw hv p25U4W3_100193Len p25U4W3_100193Checked
  simp only [p25U4W3_100193Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have hBad {Q : List Mask} (hs : Q ⊆ E') (hn : Q.Nodup)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (hCap : p24U5ACap [100,193] Q < 14) : False := by
    have ht := (hN.p24U5_prefix hn hs).2
    rw [hv',hA,Nat.sub_zero] at ht
    exact (Nat.not_le_of_lt hCap) ht
  have finish {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (hF : Q.countP (fun t => hasTwoOn paschF t == true) = 3)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [100,193] Q) (slotFamily (p24U5Old [100,193] Q) paschA paschF) 0 14 = false) : False := by
    have hr := (hN.p24U5_prefix hNodup hSub).1
    rw [hw',hv',hF,hA] at hr
    exact Bool.noConfusion (hr.symm.trans bad)
  have incoherent {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (bad : seedOK 4 (p24U5Old [100,193] Q) = false) : False := by
    have hp := hN.2.2.2.2.2.2.1
    obtain ⟨hn,_,hsep⟩ := List.nodup_append.mp (hp.symm.nodup hN.1)
    have hnQ : (p24U5Old [100,193] Q).Nodup :=
      List.nodup_append.mpr ⟨hn,hNodup,fun a ha b hb => hsep a ha b (hSub hb)⟩
    have hAll : ∀ t ∈ p24U5Old [100,193] Q, t ∈ H' := by
      intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hp.mem_iff.mp (List.mem_append_left _ ht)
      · exact hp.mem_iff.mp (List.mem_append_right _ (hSub ht))
    have coh := coherent_of_semantics hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1
    have ht := seedOK_of_coherent coh hAll hnQ
    exact Bool.noConfusion (ht.symm.trans bad)
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3073_4609_8456
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3073_4609_8480
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3073_4616_8456
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3073_4616_8480
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3073_4640_8480
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3080_4616_8464
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3080_4616_8480
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100193_suffix_3080_4640_8480
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms p25U4W3_100193PrefixCount
#print axioms p25U4W3_100193Checked
#print axioms PaschCompletion.no25U4W3Seed100193
end ShanDenseSemantics.PJ25U4W3
