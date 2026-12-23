import PJ24U4W2_ShanDensePasch24U4W2Core

namespace ShanDenseSemantics.PJ24U4W2
open ShanDenseSearch
open FanoMinus (all_from_35_chunks rowPerm rowPerm_bijection)
def p24U4W2_100137Reps : List (List Mask) := [[3073,4609], [3073,4612], [3073,4640]]
def p24U4W2_100137Tab : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,7,3,2,6,5,4,1,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (0,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (2,[2,1,0,5,4,3,7,6,8,10,9,12,11,13]),
  (1,[3,7,0,5,6,2,1,4,8,10,9,12,11,13]),
  (1,[0,7,3,2,6,5,4,1,8,9,10,11,12,13]),
  (2,[2,1,0,5,4,3,7,6,8,9,10,11,12,13]),
  (0,[2,6,5,0,7,3,4,1,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[3,7,0,5,6,2,1,4,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (0,[5,4,3,2,1,0,7,6,8,9,10,11,12,13]),
  (0,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,7,3,2,6,5,4,1,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (0,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,7,3,2,6,5,4,1,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (0,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (2,[2,1,0,5,4,3,7,6,10,8,9,12,13,11]),
  (1,[3,7,0,5,6,2,1,4,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (2,[2,1,0,5,4,3,7,6,10,9,8,13,12,11]),
  (1,[3,7,0,5,6,2,1,4,10,9,8,13,12,11]),
  (1,[0,7,3,2,6,5,4,1,9,8,10,11,13,12]),
  (2,[2,1,0,5,4,3,7,6,9,8,10,11,13,12]),
  (0,[2,6,5,0,7,3,4,1,9,8,10,11,13,12]),
  (1,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (1,[0,7,3,2,6,5,4,1,9,10,8,13,11,12]),
  (2,[2,1,0,5,4,3,7,6,9,10,8,13,11,12]),
  (0,[2,6,5,0,7,3,4,1,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[3,7,0,5,6,2,1,4,9,8,10,11,13,12]),
  (1,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (0,[5,4,3,2,1,0,7,6,9,8,10,11,13,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[3,7,0,5,6,2,1,4,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (0,[5,4,3,2,1,0,7,6,9,10,8,13,11,12])
]
def p24U4W2_100137Bits : List Bool :=
  (p24F2Prefixes [100,137]).zipWith (p24F2SymCheck [100,137] p24U4W2_100137Reps) p24U4W2_100137Tab
theorem p24U4W2_100137PrefixCount : (p24F2Prefixes [100,137]).length = 48 := by decide +kernel
theorem p24U4W2_100137Len : (p24F2Prefixes [100,137]).length = p24U4W2_100137Tab.length := by decide +kernel
private theorem p24U4W2_100137Size : p24U4W2_100137Bits.length ≤ 35*2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem p24U4W2_100137Chunk0 : (p24U4W2_100137Bits.take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem p24U4W2_100137Chunk1 : ((p24U4W2_100137Bits.drop 35).take 35).all id = true := by decide +kernel
theorem p24U4W2_100137Checked : p24U4W2_100137Bits.all id = true := by
  apply all_from_35_chunks p24U4W2_100137Bits 2 p24U4W2_100137Size
  intro j hj
  have he : j=0 ∨ j=1 := by omega
  rcases he with rfl | rfl
  · exact p24U4W2_100137Chunk0
  · exact p24U4W2_100137Chunk1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W2_100137_suffix_3073_4609 :
    let old := p24U5Old [100,137] [3073,4609]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W2_100137_suffix_3073_4609

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W2_100137_suffix_3073_4612 :
    let old := p24U5Old [100,137] [3073,4612]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p24U4W2_100137_suffix_3073_4612

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W2_100137_rescue_3073_4640_322 :
    let old := p24U5Old [100,137] [3073,4640,322]
    quickRun 4 old (slotFamily old paschA paschF) 0 13 = false := by decide +kernel
#print axioms p24U4W2_100137_rescue_3073_4640_322

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem p24U4W2_100137_rescue_3073_4640_578 :
    let old := p24U5Old [100,137] [3073,4640,578]
    quickRun 4 old (slotFamily old paschA paschF) 0 13 = false := by decide +kernel
#print axioms p24U4W2_100137_rescue_3073_4640_578

private def p24U4W2_100137Hard : List (List Mask) := [[3073,4640]]
private def p24U4W2_100137Ban (_X : List Mask) : List Mask := [322,578,1090,2114,4162,8258]
private def p24U4W2_100137AReps (_X : List Mask) : List Mask := [322,578]
private def p24U4W2_100137Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [100,137] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,137] X))))

private theorem p24U4W2_100137TwoSlotCap {X : List Mask} (hQ : X ∈ p24U4W2_100137Hard) :
    sCount ((p24U4W2_100137Stock X).map (fun (k,o) => (k,o.filter fun t => !(p24U4W2_100137Ban X).contains t)))
      false (fun _ => true) = 13 := by
  simp only [p24U4W2_100137Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  subst X
  decide +kernel

/-- Omitting the displayed slot leaves only thirteen live A slots, below the actual fourteen. -/
private theorem p24U4W2_100137TwoSlots {H E X : List Mask} (h : PaschCompletion H [100,137] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p24U4W2_100137Hard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p24U4W2_100137Ban X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,137] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,137])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [100,137] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,137] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p24U4W2_100137Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,137] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY14 : Y.countP (fun t => hasTwoOn paschF t == false) = 14 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p24U4W2_100137Ban X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p24U4W2_100137Ban X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p24U4W2_100137Ban X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p24U4W2_100137Ban X).contains t) hClean)
      false (fun _ => true)
    rw [p24U4W2_100137TwoSlotCap hQ,hCounts false,hY14] at hCount
    omega



private theorem p24U4W2_100137Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [100,137]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [100,137]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,137]).map (renameMask f)).Perm (paschPartialSeed [100,137]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p24U4W2_100137ColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p24U4W2_100137Hard) (ha : a ∈ p24U4W2_100137Ban X) :
    ∃ t ∈ p24U4W2_100137AReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,137]).map (renameMask f)).Perm (paschPartialSeed [100,137]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p24U4W2_100137Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  subst X
  change a ∈ ([322,578,1090,2114,4162,8258] : List Mask) at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨322,by decide +kernel,?_⟩
    exact p24U4W2_100137Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p24U4W2_100137Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p24U4W2_100137Pack [5,6,2,3,7,0,1,4,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p24U4W2_100137Pack [5,6,2,3,7,0,1,4,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨578,by decide +kernel,?_⟩
    exact p24U4W2_100137Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨322,by decide +kernel,?_⟩
    exact p24U4W2_100137Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p24U4W2_100137Finish {H E R : List Mask} (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hBad : quickRun 4 (p24U5Old [100,137] R) (slotFamily (p24U5Old [100,137] R) paschA paschF)
      0 (14 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)

private theorem p24U4W2_100137FinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p24U4W2_100137Hard)
    (hA : a ∈ p24U4W2_100137AReps X) : False := by
  simp only [p24U4W2_100137Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  subst X
  change a ∈ ([322,578] : List Mask) at hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl|rfl
  · exact p24U4W2_100137Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_100137_rescue_3073_4640_322
  · exact p24U4W2_100137Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_100137_rescue_3073_4640_578

private theorem p24U4W2_100137KillHard {H E X : List Mask} (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hX : X ⊆ E) (hQ : X ∈ p24U4W2_100137Hard) : False := by
  have hx : X.Nodup := by
    simp only [p24U4W2_100137Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    subst X
    decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p24U4W2_100137Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    subst X
    decide +kernel
  obtain ⟨a,ha,hBan⟩ := p24U4W2_100137TwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p24U4W2_100137ColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [100,137] E' :=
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
  exact p24U4W2_100137FinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm

theorem p24U4W2InCensus : (4,2,14) ∈ paschDegreeProfiles 24 := by decide +kernel

theorem PaschCompletion.no24U4W2Seed100137 {H E : List Mask} (h : PaschCompletion H [100,137] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 2)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  obtain ⟨R,hR,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p24F2_CanonicalActual hw hv p24U4W2_100137Len p24U4W2_100137Checked
  simp only [p24U4W2_100137Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl
  · exact p24U4W2_100137Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_100137_suffix_3073_4609
  · exact p24U4W2_100137Finish hNew hw' hv' (by decide +kernel) hSub (by decide +kernel)
      p24U4W2_100137_suffix_3073_4612
  · exact p24U4W2_100137KillHard hNew hw' hv' hSub (by decide +kernel)

#print axioms p24U4W2InCensus
#print axioms p24U4W2_100137PrefixCount
#print axioms p24U4W2_100137Checked
#print axioms PaschCompletion.no24U4W2Seed100137
end ShanDenseSemantics.PJ24U4W2
