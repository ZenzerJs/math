import U3Pivot003
import WeightedAvoid
import PaschU3DegreeCutA
namespace ShanDenseSemantics.PaschU3Pivot
open ShanDenseSearch PaschSplitCut PaschDegreeCut PaschU3Norm
inductive WTree where
  | shortage (i : Fin 14)
  | cap (k : Nat) (W : List WKey)
  | split (x : Mask) (p n : WTree)
def validates : WTree → List Mask → List Mask → Bool
  | .shortage i, old, ban => ((stockA [193] old ban).filter fun t => t.testBit i.val).length < 4
  | .cap k W, old, ban => enoughAvoid [193] old ban k W && cliques old (W.map Prod.snd) && decide (weight W < k*14)
  | .split x p n, old, ban => !(old.contains x) && validates p (x::old) ban && validates n old (x::ban)
theorem sound {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E) (tree : WTree)
    {old ban : List Mask} (hn : old.Nodup) (hs : old ⊆ H) (hseed : paschPartialSeed [193] ⊆ old)
    (hb : ∀ t ∈ ban, t ∉ H) (hf : ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ old)
    (ok : validates tree old ban = true) : False := by
  induction tree generalizing old ban with
  | shortage i =>
    have short : ((stockA [193] old ban).filter fun t => t.testBit i.val).length < 4 := of_decide_eq_true ok
    exact (Nat.not_lt_of_ge (physical_degree_stockA h hn hs hseed hb hf i)) short
  | cap k W =>
    obtain ⟨⟨en,cl⟩,below⟩ := (show (_ ∧ _) ∧ _ from by simpa only [validates,Bool.and_eq_true_iff,decide_eq_true_eq] using ok)
    exact (Nat.not_lt_of_ge (physical_weighted_avoid_cap h hn hs hb en cl)) below
  | split x p n ihP ihN =>
    obtain ⟨⟨fresh,yp⟩,yn⟩ := (show (_ ∧ _) ∧ _ from by simpa only [validates,Bool.and_eq_true_iff] using ok)
    by_cases xin : x ∈ H
    · exact ihP (List.nodup_cons.mpr ⟨by simpa using fresh,hn⟩)
        (List.cons_subset.mpr ⟨xin,hs⟩)
        (fun _ hm => List.mem_cons_of_mem _ (hseed hm)) hb
        (fun t ht htF => List.mem_cons_of_mem _ (hf t ht htF)) yp
    · exact ihN hn hs hseed (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht <;> first | exact xin | exact hb _ ht) hf yn
theorem pairFails {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (hf : f003 ⊆ H) {a b : Nat} (ha : a ∈ H) (hb : b ∈ H)
    (nd : (a::b::old003).Nodup) {tree : WTree} (ok : validates tree (a::b::old003) [] = true) : False := by
  have hs : old003 ⊆ H := List.append_subset.mpr ⟨fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht),hf⟩
  have covered := allF_in_prefix (i:=0) (j:=0) (k:=3) h (by decide) (by decide) (by decide) hf
  exact sound h tree nd (List.cons_subset.mpr ⟨ha,List.cons_subset.mpr ⟨hb,hs⟩⟩)
    (fun _ ht => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ht))) (by simp)
    (fun t ht htF => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (covered t ht htF)))) ok
#print axioms pairFails
end ShanDenseSemantics.PaschU3Pivot
