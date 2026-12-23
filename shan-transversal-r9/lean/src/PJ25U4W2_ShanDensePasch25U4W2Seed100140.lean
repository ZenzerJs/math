import PJ25U4W2_ShanDensePasch25U4W2Core

namespace ShanDenseSemantics.PJ25U4W2
open ShanDenseSearch
open FanoMinus (all_from_35_chunks rowPerm rowPerm_bijection)
def p25U4W2_100140Reps : List (List Mask) := [[3073,4609],[3073,4610],[3073,4612],[3073,4616],[3073,4624],[3076,4612],[3076,4616],[3076,4624],[3080,4616],[3080,4624],[3080,4640],[3088,4624]]
def p25U4W2_100140Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[1,0,2,5,4,3,7,6,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (7,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (6,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (10,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (11,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (6,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (10,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (8,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[1,0,2,5,4,3,7,6,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (4,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[1,0,2,5,4,3,7,6,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (7,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (6,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (7,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (6,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (8,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (10,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (8,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (10,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (11,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (11,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (3,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (3,[1,0,2,5,4,3,7,6,9,8,10,11,13,12]),
  (6,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (10,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (8,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (3,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (3,[1,0,2,5,4,3,7,6,9,10,8,13,11,12]),
  (6,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (10,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (8,[0,1,2,5,4,3,7,6,9,10,8,13,11,12])
]
def p25U4W2_100140Bits : List Bool :=
  (p24F2Prefixes [100,140]).zipWith (p24F2SymCheck [100,140] p25U4W2_100140Reps) p25U4W2_100140Witness
theorem p25U4W2_100140PrefixCount : (p24F2Prefixes [100,140]).length = 108 := by decide +kernel
theorem p25U4W2_100140Len : (p24F2Prefixes [100,140]).length = p25U4W2_100140Witness.length := by decide +kernel
private theorem p25U4W2_100140Bound : p25U4W2_100140Bits.length ≤ 35*4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_100140Chunk0 : ((p25U4W2_100140Bits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_100140Chunk1 : ((p25U4W2_100140Bits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_100140Chunk2 : ((p25U4W2_100140Bits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p25U4W2_100140Chunk3 : ((p25U4W2_100140Bits.drop (35*3)).take 35).all id = true := by decide +kernel
theorem p25U4W2_100140Checked : p25U4W2_100140Bits.all id = true := by
  apply all_from_35_chunks p25U4W2_100140Bits 4 p25U4W2_100140Bound
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact p25U4W2_100140Chunk0
  · exact p25U4W2_100140Chunk1
  · exact p25U4W2_100140Chunk2
  · exact p25U4W2_100140Chunk3

#print axioms p25U4W2_100140PrefixCount
#print axioms p25U4W2_100140Checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3073_4609 :
    let old := paschPartialSeed [100,140] ++ [3073,4609]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3073_4610 :
    let old := paschPartialSeed [100,140] ++ [3073,4610]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3073_4612 :
    let old := paschPartialSeed [100,140] ++ [3073,4612]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3073_4616 :
    let old := paschPartialSeed [100,140] ++ [3073,4616]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3073_4624 :
    let old := paschPartialSeed [100,140] ++ [3073,4624]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3076_4616 :
    let old := paschPartialSeed [100,140] ++ [3076,4616]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3076_4624 :
    let old := paschPartialSeed [100,140] ++ [3076,4624]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3080_4616 :
    let old := paschPartialSeed [100,140] ++ [3080,4616]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3080_4624 :
    let old := paschPartialSeed [100,140] ++ [3080,4624]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3080_4640 :
    let old := paschPartialSeed [100,140] ++ [3080,4640]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_suffix_3088_4624 :
    let old := paschPartialSeed [100,140] ++ [3088,4624]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem p25U4W2_100140_rescue_3076_4612_276 :
    let old := paschPartialSeed [100,140] ++ [3076,4612,276]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

private def p25U4W2_100140Hard : List (List Mask) := [[3076,4612]]
private def p25U4W2_100140Ban (_X : List Mask) : List Mask := [276,8212]
private def p25U4W2_100140AReps (_X : List Mask) : List Mask := [276]

private def p25U4W2_100140Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [100,140] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,140] X))))

private theorem p25U4W2_100140TwoSlotCap {X : List Mask} (hQ : X ∈ p25U4W2_100140Hard) :
    sCount ((p25U4W2_100140Stock X).map (fun (k,o) => (k,o.filter fun t => !(p25U4W2_100140Ban X).contains t)))
      false (fun _ => true) = 14 := by
  simp only [p25U4W2_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  subst X
  decide +kernel

/-- Deleting the displayed two options drops actual A-slot capacity to fourteen. -/
private theorem p25U4W2_100140TwoSlots {H E X : List Mask} (h : PaschCompletion H [100,140] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p25U4W2_100140Hard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p25U4W2_100140Ban X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,140] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,140])).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old [100,140] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,140] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p25U4W2_100140Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,140] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY15 : Y.countP (fun t => hasTwoOn paschF t == false) = 15 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p25U4W2_100140Ban X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p25U4W2_100140Ban X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p25U4W2_100140Ban X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p25U4W2_100140Ban X).contains t) hClean)
      false (fun _ => true)
    rw [p25U4W2_100140TwoSlotCap hQ,hCounts false,hY15] at hCount
    omega



private theorem p25U4W2_100140Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [100,140]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [100,140]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,140]).map (renameMask f)).Perm (paschPartialSeed [100,140]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p25U4W2_100140ColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p25U4W2_100140Hard) (ha : a ∈ p25U4W2_100140Ban X) :
    ∃ t ∈ p25U4W2_100140AReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,140]).map (renameMask f)).Perm (paschPartialSeed [100,140]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p25U4W2_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  subst X
  change a ∈ ([276,8212] : List Mask) at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U4W2_100140Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨276,by decide +kernel,?_⟩
    exact p25U4W2_100140Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p25U4W2_100140Finish {H E R : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hBad : quickRun 4 (p24U5Old [100,140] R) (slotFamily (p24U5Old [100,140] R) paschA paschF)
      0 (15 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)

private theorem p25U4W2_100140FinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p25U4W2_100140Hard)
    (hA : a ∈ p25U4W2_100140AReps X) : False := by
  simp only [p25U4W2_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  subst X
  change a ∈ ([276] : List Mask) at hA
  have ha := List.mem_singleton.mp hA
  subst a
  exact p25U4W2_100140Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
    p25U4W2_100140_rescue_3076_4612_276

private theorem p25U4W2_100140KillHard {H E X : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : X ⊆ E) (hQ : X ∈ p25U4W2_100140Hard) : False := by
  have hx : X.Nodup := by
    simp only [p25U4W2_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    subst X
    decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p25U4W2_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    subst X
    decide +kernel
  obtain ⟨a,ha,hBan⟩ := p25U4W2_100140TwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p25U4W2_100140ColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [100,140] E' :=
    h.renameSeed hi hs hSeed side
  have hc (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side]
  have hSub : (X ++ [m]) ⊆ E' := by
    intro t ht
    rcases List.mem_append.mp ht with hIn | hLast
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr hIn)
      exact List.mem_map.mpr ⟨z,hX hz,rfl⟩
    · have ht' : t = m := List.mem_singleton.mp hLast
      subst t
      exact List.mem_map.mpr ⟨a,ha,hFA⟩
  exact p25U4W2_100140FinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm

theorem PaschCompletion.no25U4W2Seed100140 {H E : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F2_CanonicalActual hw hv p25U4W2_100140Len p25U4W2_100140Checked
  simp only [p25U4W2_100140Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have finish {Q : List Mask} (hQ : Q ⊆ E') (hN : Q.Nodup)
      (hT : Q.countP (fun t => hasTwoOn paschF t == true) = 2)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [100,140] Q) (slotFamily (p24U5Old [100,140] Q) paschA paschF) 0 15 = false) : False := by
    have hr := (hNew.p24U5_prefix hN hQ).1
    rw [hw',hv',hT,hA] at hr
    exact Bool.noConfusion (hr.symm.trans bad)
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3073_4609
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3073_4610
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3073_4612
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3073_4616
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3073_4624
  · exact p25U4W2_100140KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3076_4616
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3076_4624
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3080_4616
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3080_4624
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3080_4640
  · exact finish hSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W2_100140_suffix_3088_4624

#print axioms PaschCompletion.no25U4W2Seed100140
end ShanDenseSemantics.PJ25U4W2
