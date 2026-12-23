import PJ25U3W3_ShanDensePasch25U3W3Seed193Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm rowPerm_bijection)

def p25U3W3_73Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [73] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [73] X))))


/-- An actual completion needs an option from ban whenever deleting ban makes
    the cleaned suffix A capacity too small. Does not guess the omitted slots. -/
theorem PaschCompletion.p25U3W3_73ForceAfter {H E X B : List Mask} (h : PaschCompletion H [73] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : X ⊆ E) (hx : X.Nodup)
    (hBound : sCount ((p25U3W3_73Stock X).map (fun (k,o) =>
      (k,o.filter fun t => !B.contains t))) false (fun _ => true) <
        15 - X.countP (fun t => hasTwoOn paschF t == false)) :
    ∃ a ∈ E, a ∈ B := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [73] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [73])).trans hp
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
  have hPH := (hPerm.append_left (p24U5Old [73] X)).trans hP
  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [73] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p25U3W3_73Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [73] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hv] at hCt
  have hNeed : Y.countP (fun t => hasTwoOn paschF t == false) =
      15 - X.countP (fun t => hasTwoOn paschF t == false) := by omega
  by_cases hs : ∃ a ∈ E, a ∈ B
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!B.contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ B := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !B.contains t) hClean)
      false (fun _ => true)
    rw [hCounts false,hNeed] at hCount
    exact (Nat.not_le_of_lt hBound) hCount

theorem p25U3W3_73Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [73]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [73]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩


theorem p25U3W3_73Finish {H E R : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hBad : quickRun 4 (p24U5Old [73] R) (slotFamily (p24U5Old [73] R) paschA paschF)
      0 (15 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)


theorem PaschCompletion.p25U3W3_73MoveChoice {H E X : List Mask}
    (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hX : X ⊆ E) {a m : Mask} (ha : a ∈ E)
    (hColor : ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [73]).map (renameMask f)).Perm (paschPartialSeed [73]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = m) :
    ∃ H' E' : List Mask, PaschCompletion H' [73] E' ∧ (X++[m]) ⊆ E' ∧
      E'.countP (fun t => hasTwoOn paschF t == true) = 3 ∧
      E'.countP (fun t => hasTwoOn paschF t == false) = 15 := by
  obtain ⟨f,hi,hs,hSeed,hMap,side,hFA⟩ := hColor
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [73] E' :=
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
  exact ⟨_,_,hNew,hSub,(hc true).trans hw,(hc false).trans hv⟩


end ShanDenseSemantics.PJ25U3W3
