import WeightedAvoid
import PaschU3DegreeCutA

namespace ShanDenseSemantics.PaschGenericDegreeTree
open ShanDenseSearch PaschSplitCut PaschDegreeCut

inductive WTree where
 | shortage (i : Label)
 | cap (k : Nat) (W : List WKey)
 | split (x : Mask) (p n : WTree)
 deriving Inhabited

def check (D : List Mask) (target : Nat) : WTree → List Mask → List Mask → Bool
 | .shortage i, old, ban => ((stockA D old ban).filter fun t => t.testBit i.val).length < 4
 | .cap k W, old, ban => enoughAvoid D old ban k W && cliques old (W.map Prod.snd) && decide (weight W < k*target)
 | .split x p n, old, ban => !(old.contains x) && check D target p (x::old) ban && check D target n old (x::ban)

theorem sound {m u w v target : Nat} {H D E : List Mask}
    (h : BBPhysical m u w v H D E) (hv : target ≤ v) (tree : WTree)
    {old ban : List Mask} (hn : old.Nodup) (hs : old ⊆ H) (hseed : paschPartialSeed D ⊆ old)
    (hb : ∀ t ∈ ban, t ∉ H) (hf : ∀ t ∈ E, hasTwoOn paschF t = true → t ∈ old)
    (ok : check D target tree old ban = true) : False := by
  induction tree generalizing old ban with
  | shortage i =>
    have short : ((stockA D old ban).filter fun t => t.testBit i.val).length < 4 := of_decide_eq_true ok
    exact (Nat.not_lt_of_ge (physical_degree_stockA h hn hs hseed hb hf i)) short
  | cap k W =>
    obtain ⟨⟨en,cl⟩,below⟩ := (show (_ ∧ _) ∧ _ from by simpa only [check,Bool.and_eq_true_iff,decide_eq_true_eq] using ok)
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left k hv) (physical_weighted_avoid_cap h hn hs hb en cl))) below
  | split x p n ihP ihN =>
    obtain ⟨⟨fresh,yp⟩,yn⟩ := (show (_ ∧ _) ∧ _ from by simpa only [check,Bool.and_eq_true_iff] using ok)
    by_cases xin : x ∈ H
    · exact ihP (List.nodup_cons.mpr ⟨by simpa using fresh,hn⟩)
        (List.cons_subset.mpr ⟨xin,hs⟩)
        (fun _ hm => List.mem_cons_of_mem _ (hseed hm)) hb
        (fun t ht htF => List.mem_cons_of_mem _ (hf t ht htF)) yp
    · exact ihN hn hs hseed (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht <;> first | exact xin | exact hb _ ht) hf yn

theorem with_exactF {m u w v target : Nat} {H D E FF : List Mask}
    (h : BBPhysical m u w v H D E) (hv : target ≤ v)
    (he : (E.filter (hasTwoOn paschF)).Perm FF)
    (hn : (paschPartialSeed D ++ FF).Nodup) {tree : WTree}
    (ok : check D target tree (paschPartialSeed D ++ FF) [] = true) : False := by
  have hs : paschPartialSeed D ++ FF ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · exact h.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
  exact sound h hv tree hn hs (fun _ ht => List.mem_append_left _ ht) (by simp)
    (fun _ ht htF => List.mem_append_right _ (he.mem_iff.mp (List.mem_filter.mpr ⟨ht,htF⟩))) ok

#print axioms with_exactF
end ShanDenseSemantics.PaschGenericDegreeTree
