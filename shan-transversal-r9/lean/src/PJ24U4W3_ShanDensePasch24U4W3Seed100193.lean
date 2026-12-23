import PJ24U4W3_ShanDensePasch24U4W3Seed100193Numbers

namespace ShanDenseSemantics.PJ24U4W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def p24U4W3_100193Reps : List (List Mask) := [[3073,4609,8449],[3073,4609,8456],[3073,4609,8480],[3073,4616,8456],[3073,4616,8464],[3073,4616,8480],[3073,4640,8480],[3080,4616,8456],[3080,4616,8464],[3080,4616,8480],[3080,4624,8480],[3080,4640,8480],[3104,4640,8480]]
def p24U4W3_100193Witness : List (Nat × List Label) := [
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
def p24U4W3_100193Bits : List Bool :=
  (p25F3Prefixes [100,193]).zipWith (p25F3SymCheck [100,193] p24U4W3_100193Reps) p24U4W3_100193Witness
theorem p24U4W3_100193PrefixCount : (p25F3Prefixes [100,193]).length = 64 := by decide +kernel
theorem p24U4W3_100193Len : (p25F3Prefixes [100,193]).length = p24U4W3_100193Witness.length := by decide +kernel
private theorem p24U4W3_100193Bound : p24U4W3_100193Bits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p24U4W3_100193Chunk0 : (p24U4W3_100193Bits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem p24U4W3_100193Chunk1 : ((p24U4W3_100193Bits.drop 35).take 35).all id = true := by decide +kernel
theorem p24U4W3_100193Checked : p24U4W3_100193Bits.all id = true := by
  apply all_from_35_chunks p24U4W3_100193Bits 2 p24U4W3_100193Bound
  intro j hj
  have h : j=0 ∨ j=1 := by omega
  rcases h with rfl | rfl
  · exact p24U4W3_100193Chunk0
  · exact p24U4W3_100193Chunk1


private def p24U4W3_100193Hard : List (List Mask) := [[3073,4609,8480],[3073,4616,8480],[3073,4640,8480],[3080,4640,8480]]
private def p24U4W3_100193Ban (X : List Mask) : List Mask := if X=[3073,4609,8480] then [266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210,392,648,1160,2184,4232,8328] else if X=[3073,4616,8480] then [265,8201,530,4114,656,4240,642,1154,2178,4226] else if X=[3073,4640,8480] then [266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210,392,648,1160,2184,4232,8328] else [1042,2066,1044,2068,1104,2128,1168,2192]
private def p24U4W3_100193AReps (X : List Mask) : List Mask := if X=[3073,4609,8480] then [274,648] else if X=[3073,4616,8480] then [265,530,642,1154] else if X=[3073,4640,8480] then [266,1034] else [1168,1104]

private def p24U4W3_100193Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [100,193] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,193] X))))

private theorem p24U4W3_100193TwoSlotCap {X : List Mask} (hQ : X ∈ p24U4W3_100193Hard) :
    sCount ((p24U4W3_100193Stock X).map (fun (k,o) => (k,o.filter fun t => !(p24U4W3_100193Ban X).contains t)))
      false (fun _ => true) = 12 := by
  simp only [p24U4W3_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl <;> decide +kernel

/-- Omitting the displayed slots leaves only twelve live A slots, below the actual thirteen. -/
private theorem p24U4W3_100193TwoSlots {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p24U4W3_100193Hard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p24U4W3_100193Ban X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,193] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,193])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [100,193] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,193] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p24U4W3_100193Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,193] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY13 : Y.countP (fun t => hasTwoOn paschF t == false) = 13 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p24U4W3_100193Ban X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p24U4W3_100193Ban X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p24U4W3_100193Ban X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p24U4W3_100193Ban X).contains t) hClean)
      false (fun _ => true)
    rw [p24U4W3_100193TwoSlotCap hQ,hCounts false,hY13] at hCount
    omega



private theorem p24U4W3_100193Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [100,193]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [100,193]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p24U4W3_100193ColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p24U4W3_100193Hard) (ha : a ∈ p24U4W3_100193Ban X) :
    ∃ t ∈ p24U4W3_100193AReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p24U4W3_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl
  · change a ∈ ([266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210,392,648,1160,2184,4232,8328] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨274,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨274,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨274,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,4,3,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,4,3,5,2,1,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,4,3,5,2,1,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,4,3,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨274,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨274,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,4,3,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨648,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨274,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,4,3,5,2,1,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([265,8201,530,4114,656,4240,642,1154,2178,4226] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨265,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨265,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨530,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨530,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨530,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨530,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨642,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1154,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1154,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨642,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210,392,648,1160,2184,4232,8328] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,4,3,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1034,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([1042,2066,1044,2068,1104,2128,1168,2192] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨1168,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1168,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1104,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1104,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1104,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1104,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1168,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1168,by decide +kernel,?_⟩
      exact p24U4W3_100193Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24U4W3_100193Finish {H E R : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hBad : quickRun 4 (p24U5Old [100,193] R) (slotFamily (p24U5Old [100,193] R) paschA paschF)
      0 (13 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)

private theorem p24U4W3_100193FinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p24U4W3_100193Hard)
    (hA : a ∈ p24U4W3_100193AReps X) : False := by
  simp only [p24U4W3_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl
  · change a ∈ ([274,648] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4609_8480_274
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4609_8480_648
  · change a ∈ ([265,530,642,1154] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl|rfl|rfl
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4616_8480_265
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4616_8480_530
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4616_8480_642
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4616_8480_1154
  · change a ∈ ([266,1034] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4640_8480_266
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3073_4640_8480_1034
  · change a ∈ ([1168,1104] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3080_4640_8480_1168
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3080_4640_8480_1104

private theorem p24U4W3_100193KillHard {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hX : X ⊆ E) (hQ : X ∈ p24U4W3_100193Hard) : False := by
  have hx : X.Nodup := by
    simp only [p24U4W3_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl|rfl|rfl <;> decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p24U4W3_100193Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨a,ha,hBan⟩ := p24U4W3_100193TwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p24U4W3_100193ColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [100,193] E' :=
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
  exact p24U4W3_100193FinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm


private def p24U4W3_100193ExtraHard : List (List Mask) := [[3073,4609,8449],[3080,4616,8480]]
private def p24U4W3_100193ExtraBan (X : List Mask) : List Mask := if X=[3073,4609,8449] then [268,524,1036,2060,4108,8204] else [266,8202,392,8328,546,1058,2082,4130,672,1184,2208,4256]
private def p24U4W3_100193ExtraAReps (X : List Mask) : List Mask := if X=[3073,4609,8449] then [268] else [266,546]

private def p24U4W3_100193ExtraStock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [100,193] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,193] X))))

private theorem p24U4W3_100193ExtraTwoSlotCap {X : List Mask} (hQ : X ∈ p24U4W3_100193ExtraHard) :
    sCount ((p24U4W3_100193ExtraStock X).map (fun (k,o) => (k,o.filter fun t => !(p24U4W3_100193ExtraBan X).contains t)))
      false (fun _ => true) = 12 := by
  simp only [p24U4W3_100193ExtraHard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl <;> decide +kernel

/-- Omitting the displayed slots leaves only twelve live A slots, below the actual thirteen. -/
private theorem p24U4W3_100193ExtraTwoSlots {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p24U4W3_100193ExtraHard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p24U4W3_100193ExtraBan X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,193] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,193])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [100,193] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,193] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p24U4W3_100193ExtraStock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,193] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY13 : Y.countP (fun t => hasTwoOn paschF t == false) = 13 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p24U4W3_100193ExtraBan X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p24U4W3_100193ExtraBan X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p24U4W3_100193ExtraBan X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p24U4W3_100193ExtraBan X).contains t) hClean)
      false (fun _ => true)
    rw [p24U4W3_100193ExtraTwoSlotCap hQ,hCounts false,hY13] at hCount
    omega



private theorem p24U4W3_100193ExtraPack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [100,193]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [100,193]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p24U4W3_100193ExtraColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p24U4W3_100193ExtraHard) (ha : a ∈ p24U4W3_100193ExtraBan X) :
    ∃ t ∈ p24U4W3_100193ExtraAReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,193]).map (renameMask f)).Perm (paschPartialSeed [100,193]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p24U4W3_100193ExtraHard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · change a ∈ ([268,524,1036,2060,4108,8204] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,9,10,8,13,11,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,9,11,13,8,10,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨268,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([266,8202,392,8328,546,1058,2082,4130,672,1184,2208,4256] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨266,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,7,6,3,4,5,2,1,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,7,6,3,4,5,2,1,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,7,6,3,4,5,2,1,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,7,6,3,4,5,2,1,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨546,by decide +kernel,?_⟩
      exact p24U4W3_100193ExtraPack [0,7,6,3,4,5,2,1,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24U4W3_100193ExtraFinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p24U4W3_100193ExtraHard)
    (hA : a ∈ p24U4W3_100193ExtraAReps X) : False := by
  simp only [p24U4W3_100193ExtraHard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · change a ∈ ([268] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    subst a
    exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
      p24U4W3_100193_rescue_3073_4609_8449_268
  · change a ∈ ([266,546] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3080_4616_8480_266
    · exact p24U4W3_100193Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p24U4W3_100193_rescue_3080_4616_8480_546

private theorem p24U4W3_100193ExtraKillHard {H E X : List Mask} (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13)
    (hX : X ⊆ E) (hQ : X ∈ p24U4W3_100193ExtraHard) : False := by
  have hx : X.Nodup := by
    simp only [p24U4W3_100193ExtraHard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl <;> decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p24U4W3_100193ExtraHard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl <;> decide +kernel
  obtain ⟨a,ha,hBan⟩ := p24U4W3_100193ExtraTwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p24U4W3_100193ExtraColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [100,193] E' :=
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
  exact p24U4W3_100193ExtraFinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm


/-- Actual (24,4,3,13) exclusion for the fixed seed [100,193]. -/
theorem PaschCompletion.no24U4W3Seed100193 {H E : List Mask}
    (h : PaschCompletion H [100,193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 13) : False := by
  obtain ⟨R,hR,H',E',hN,hS,hw',hv'⟩ :=
    h.p25F3_CanonicalActual hw hv p24U4W3_100193Len p24U4W3_100193Checked
  simp only [p24U4W3_100193Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have hBad {Q : List Mask} (hs : Q ⊆ E') (hn : Q.Nodup)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (hCap : p24U5ACap [100,193] Q < 13) : False := by
    have ht := (hN.p24U5_prefix hn hs).2
    rw [hv',hA,Nat.sub_zero] at ht
    exact (Nat.not_le_of_lt hCap) ht
  have finish {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (hF : Q.countP (fun t => hasTwoOn paschF t == true) = 3)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [100,193] Q) (slotFamily (p24U5Old [100,193] Q) paschA paschF) 0 13 = false) : False := by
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
  · exact p24U4W3_100193ExtraKillHard hN hw' hv' hS (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p24U4W3_100193_suffix_3073_4609_8456
  · exact p24U4W3_100193KillHard hN hw' hv' hS (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p24U4W3_100193_suffix_3073_4616_8456
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact p24U4W3_100193KillHard hN hw' hv' hS (by decide +kernel)
  · exact p24U4W3_100193KillHard hN hw' hv' hS (by decide +kernel)
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p24U4W3_100193_suffix_3080_4616_8464
  · exact p24U4W3_100193ExtraKillHard hN hw' hv' hS (by decide +kernel)
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact p24U4W3_100193KillHard hN hw' hv' hS (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p24U4W3_100193_suffix_3104_4640_8480

#print axioms p24U4W3_100193PrefixCount
#print axioms p24U4W3_100193Checked
#print axioms PaschCompletion.no24U4W3Seed100193
end ShanDenseSemantics.PJ24U4W3
