import M2434CensusChunk0

namespace ShanDenseSemantics.FanoMinus.M2434Census
open ShanDenseSearch
structure PrefixCut where
  slots : List Slot
  need : Nat
  chosen : List Mask
  deriving DecidableEq

def run (c : PrefixCut) : List (List Mask) := prefixGrow c.slots c.need c.chosen

def cut : PrefixCut → List PrefixCut
  | ⟨L,0,D⟩ => [⟨L,0,D⟩]
  | ⟨[],_+1,_⟩ => []
  | ⟨(_,o)::tail,n+1,D⟩ =>
      ⟨tail,n+1,D⟩ :: ((o.filter (fun t => D.all (linearPair t))).map (fun t => ⟨tail,n,D++[t]⟩))

theorem cut_run (c : PrefixCut) : (cut c).flatMap run = run c := by
  rcases c with ⟨S,n,D⟩
  cases n with
  | zero => simp [cut,run,prefixGrow]
  | succ n =>
    cases S with
    | nil => simp [cut,run,prefixGrow]
    | cons x tail =>
      rcases x with ⟨k,o⟩
      simp [cut,run,prefixGrow,List.flatMap_map]

def frontier : Nat → PrefixCut → List PrefixCut
  | 0,c => [c]
  | d+1,c => (cut c).flatMap (frontier d)

theorem frontier_run (d : Nat) (c : PrefixCut) : (frontier d c).flatMap run = run c := by
  induction d generalizing c with
  | zero => simp [frontier]
  | succ d ih => simp [frontier,List.flatMap_assoc,ih,cut_run]

def startCut : PrefixCut := ⟨prefixSlotsFor 5 3,4,[]⟩
abbrev Covers (L : List (List Mask)) : Prop :=
  ∀ {W : List Mask}, W ∈ L →
    ∃ B ∈ reps, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((seed 5 3).map (renameMask f)).Perm (seed 5 3) ∧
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

theorem cover_frontier (d : Nat)
    (h : ∀ c ∈ frontier d startCut, Covers (run c)) : PrefixOrbitCover 5 3 4 reps := by
  intro W hW
  change W ∈ run startCut at hW
  rw [← frontier_run d startCut] at hW
  obtain ⟨c,hc,hWc⟩ := List.mem_flatMap.mp hW
  exact h c hc hWc

#print axioms cover_frontier
end ShanDenseSemantics.FanoMinus.M2434Census

