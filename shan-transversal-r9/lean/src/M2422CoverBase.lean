import M2422Table
import M2425CutBase
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
open M2425Census (PrefixCut run frontier frontier_run)
def check (W : List Mask) (C : List Label × Nat) : Bool :=
  match reps[C.2]? with
  | none => false
  | some B =>
    let f := rowPerm C.1
    decide (C.1.Nodup ∧ C.1.length = 14) &&
    ((seed 5 2).map (renameMask f)).isPerm (seed 5 2) &&
    (W.map (renameMask f)).isPerm B &&
    (List.finRange 14).all (fun p => decide ((f p).val < 7 ↔ p.val < 7))

abbrev Covers (L : List (List Mask)) : Prop :=
  ∀ {W : List Mask}, W ∈ L →
    ∃ B ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((seed 5 2).map (renameMask f)).Perm (seed 5 2) ∧
      (W.map (renameMask f)).Perm B ∧ (∀ p : Label, (f p).val < 7 ↔ p.val < 7)

theorem cover_checked {L : List (List Mask)} {cert : List (List Label × Nat)}
    (hl : L.length=cert.length) (hc : (L.zipWith check cert).all id = true) : Covers L := by
  intro W hW
  obtain ⟨Q,_,ht⟩ := zipAll_extract _ _ _ hl hc hW
  cases h : reps[Q.2]? with
  | none => simp [check,h] at ht
  | some B =>
      unfold check at ht
      rw [h] at ht
      have h₀ := (Bool.and_eq_true_iff.mp ht).1
      have h₁ := (Bool.and_eq_true_iff.mp h₀).1
      have h₂ := (Bool.and_eq_true_iff.mp h₁).1
      have hSeed := (Bool.and_eq_true_iff.mp h₁).2
      have hResid := (Bool.and_eq_true_iff.mp h₀).2
      have hSide := (Bool.and_eq_true_iff.mp ht).2
      have hL : Q.1.Nodup ∧ Q.1.length=14 := of_decide_eq_true h₂
      obtain ⟨hi,hs⟩ := rowPerm_bijection hL.2 hL.1
      have hm := List.getElem?_eq_some_iff.mp h
      refine ⟨B,List.mem_iff_getElem.mpr ⟨Q.2,hm.1,hm.2⟩,rowPerm Q.1,hi,hs,List.isPerm_iff.mp hSeed,
        List.isPerm_iff.mp hResid,?_⟩
      intro p
      exact of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p))

end ShanDenseSemantics.FanoMinus.M2422
