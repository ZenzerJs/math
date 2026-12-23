import PJ24U4W2_ShanDensePasch24U4W2Seed7382Numbers

namespace ShanDenseSemantics.PJ24U4W2
open ShanDenseSearch
open FanoMinus (all_from_35_chunks rowPerm rowPerm_bijection)
def p24U4W2_7382Reps : List (List Mask) := [[3073,4609], [3073,4610], [3073,4612], [3073,4616], [3073,4624], [3073,4640], [3076,4612], [3076,4640]]
def p24U4W2_7382Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (4,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (3,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (5,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (5,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (0,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (2,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (5,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (2,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (6,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (4,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (3,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (5,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (4,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (3,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (5,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (5,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (5,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (5,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (0,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (1,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (2,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (0,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (2,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (5,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (1,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (0,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (2,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (1,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (0,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (2,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (2,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (6,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (2,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (6,[3,4,5,0,1,2,6,7,9,10,8,13,11,12])
]
def p24U4W2_7382Bits : List Bool :=
  (p24F2Prefixes [73,82]).zipWith (p24F2SymCheck [73,82] p24U4W2_7382Reps) p24U4W2_7382Witness
theorem p24U4W2_7382PrefixCount : (p24F2Prefixes [73,82]).length = 108 := by decide +kernel
theorem p24U4W2_7382Len : (p24F2Prefixes [73,82]).length = p24U4W2_7382Witness.length := by decide +kernel
private theorem p24U4W2_7382Bound : p24U4W2_7382Bits.length ≤ 35*4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p24U4W2_7382Chunk0 : ((p24U4W2_7382Bits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p24U4W2_7382Chunk1 : ((p24U4W2_7382Bits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p24U4W2_7382Chunk2 : ((p24U4W2_7382Bits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p24U4W2_7382Chunk3 : ((p24U4W2_7382Bits.drop (35*3)).take 35).all id = true := by decide +kernel
theorem p24U4W2_7382Checked : p24U4W2_7382Bits.all id = true := by
  apply all_from_35_chunks p24U4W2_7382Bits 4 p24U4W2_7382Bound
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact p24U4W2_7382Chunk0
  · exact p24U4W2_7382Chunk1
  · exact p24U4W2_7382Chunk2
  · exact p24U4W2_7382Chunk3

#print axioms p24U4W2_7382PrefixCount
#print axioms p24U4W2_7382Checked


private def p24U4W2_7382Hard : List (List Mask) := [[3073,4610],[3073,4612],[3073,4616],[3073,4624]]
private def p24U4W2_7382Ban (X : List Mask) : List Mask :=
  if X=[3073,4610] then [580,1092,2116,4164,644,1156,2180,4228] else if X=[3073,4612] then [289,545,4129,8225,268,1036,2060,8204] else if X=[3073,4616] then [289,545,4129,8225,268,1036,2060,8204] else [386,642,1154,2178,4226,8322,392,648,1160,2184,4232,8328]
private def p24U4W2_7382AReps (X : List Mask) : List Mask :=
  if X=[3073,4610] then [580,644] else if X=[3073,4612] then [289,545,268,1036] else if X=[3073,4616] then [268,545] else [386,642,648]

private def p24U4W2_7382Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [73,82] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [73,82] X))))

private theorem p24U4W2_7382TwoSlotCap {X : List Mask} (hQ : X ∈ p24U4W2_7382Hard) :
    sCount ((p24U4W2_7382Stock X).map (fun (k,o) => (k,o.filter fun t => !(p24U4W2_7382Ban X).contains t)))
      false (fun _ => true) = 13 := by
  simp only [p24U4W2_7382Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl <;> decide +kernel

/-- Omitting the displayed slots leaves only thirteen live A slots, below the actual fourteen. -/
private theorem p24U4W2_7382TwoSlots {H E X : List Mask} (h : PaschCompletion H [73,82] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p24U4W2_7382Hard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p24U4W2_7382Ban X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [73,82] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [73,82])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [73,82] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [73,82] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p24U4W2_7382Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [73,82] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY14 : Y.countP (fun t => hasTwoOn paschF t == false) = 14 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p24U4W2_7382Ban X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p24U4W2_7382Ban X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p24U4W2_7382Ban X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p24U4W2_7382Ban X).contains t) hClean)
      false (fun _ => true)
    rw [p24U4W2_7382TwoSlotCap hQ,hCounts false,hY14] at hCount
    omega



private theorem p24U4W2_7382Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [73,82]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [73,82]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73,82]).map (renameMask f)).Perm (paschPartialSeed [73,82]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p24U4W2_7382ColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p24U4W2_7382Hard) (ha : a ∈ p24U4W2_7382Ban X) :
    ∃ t ∈ p24U4W2_7382AReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73,82]).map (renameMask f)).Perm (paschPartialSeed [73,82]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p24U4W2_7382Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl
  · change a ∈ ([580,1092,2116,4164,644,1156,2180,4228] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨580,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨580,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [1,0,2,4,3,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨580,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [1,0,2,4,3,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨580,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨644,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨644,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [1,0,2,4,3,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨644,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [1,0,2,4,3,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨644,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([289,545,4129,8225,268,1036,2060,8204] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨289,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨545,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨545,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨289,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1036,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1036,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([289,545,4129,8225,268,1036,2060,8204] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [3,4,5,0,1,2,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨545,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨545,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [3,4,5,0,1,2,6,7,13,10,12,9,11,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨545,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [3,4,5,0,1,2,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨545,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [3,4,5,0,1,2,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([386,642,1154,2178,4226,8322,392,648,1160,2184,4232,8328] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨386,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨642,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [4,3,5,1,0,2,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [4,3,5,1,0,2,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨642,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨386,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨386,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [4,3,5,1,0,2,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨642,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [4,3,5,1,0,2,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨642,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [4,3,5,1,0,2,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨386,by decide +kernel,?_⟩
      exact p24U4W2_7382Pack [4,3,5,1,0,2,6,7,13,10,12,9,11,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24U4W2_7382Finish {H E R : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hBad : quickRun 4 (p24U5Old [73,82] R) (slotFamily (p24U5Old [73,82] R) paschA paschF)
      0 (14 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)

private theorem p24U4W2_7382FinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p24U4W2_7382Hard)
    (hA : a ∈ p24U4W2_7382AReps X) : False := by
  simp only [p24U4W2_7382Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl
  · change a ∈ ([580,644] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4610_580
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4610_644
  · change a ∈ ([289,545,268,1036] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl|rfl|rfl
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4612_289
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4612_545
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4612_268
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4612_1036
  · change a ∈ ([268,545] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4616_268
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4616_545
  · change a ∈ ([386,642,648] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl|rfl
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4624_386
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4624_642
    · exact p24U4W2_7382Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W2_7382_rescue_3073_4624_648

private theorem p24U4W2_7382KillHard {H E X : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hX : X ⊆ E) (hQ : X ∈ p24U4W2_7382Hard) : False := by
  have hx : X.Nodup := by
    simp only [p24U4W2_7382Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl|rfl|rfl <;> decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p24U4W2_7382Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨a,ha,hBan⟩ := p24U4W2_7382TwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p24U4W2_7382ColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [73,82] E' :=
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
  exact p24U4W2_7382FinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm

theorem PaschCompletion.no24U4W2Seed7382 {H E : List Mask} (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F2_CanonicalActual hw hv p24U4W2_7382Len p24U4W2_7382Checked
  simp only [p24U4W2_7382Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p24U4W2_7382Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_7382_suffix_3073_4609
  · exact p24U4W2_7382KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact p24U4W2_7382KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact p24U4W2_7382KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact p24U4W2_7382KillHard hNew hw' hv' hSub (by decide +kernel)
  · exact p24U4W2_7382Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_7382_suffix_3073_4640
  · exact p24U4W2_7382Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_7382_suffix_3076_4612
  · exact p24U4W2_7382Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_7382_suffix_3076_4640

#print axioms PaschCompletion.no24U4W2Seed7382
end ShanDenseSemantics.PJ24U4W2
