import WeightedAvoid
import PaschU3DegreeCutA
namespace ShanDenseSemantics.PaschW273Cert15
open ShanDenseSearch PaschDegreeCut PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def o : List Mask := paschPartialSeed [73] ++ [3073,4616]
theorem oSub {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) : o ⊆ H := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
  · exact h.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)

theorem labelHit {m v : Nat} {H E old cand : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) (hold : old.Nodup)
    (hs : old ⊆ H) (ho : o ⊆ old) (i : Label)
    (hk : ((stockA [73] old (cand ++ [])).filter fun t => t.testBit i.val).length < 4) :
    ∃ t ∈ cand, t ∈ H := by
  apply physical_degree_hitsA h hold hs (fun _ ht => ho (List.mem_append_left _ ht)) (ban:=[]) (by simp) _ i hk
  intro t ht htF
  exact ho (List.mem_append_right _ (he.mem_iff.mp (List.mem_filter.mpr ⟨ht,htF⟩)))

end ShanDenseSemantics.PaschW273Cert15
