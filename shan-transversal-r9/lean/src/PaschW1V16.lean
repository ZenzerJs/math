import PaschFinalTwoJoins
import PaschW1Exclude733073
import W1S193Final
import W1BEnd
namespace ShanDenseSemantics.PaschW1V16
open ShanDenseSearch PaschFinalTwoJoins

private theorem fromE {m u w v d : Nat} {H E : List Mask} (h : BBPhysical m u w v H [d] E)
    {r : Mask} (he : E.filter (hasTwoOn paschF) = [r]) : r ∈ H := by
  have hm : r ∈ E.filter (hasTwoOn paschF) := by simp [he]
  exact h.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp hm).1)

theorem bb_w1_v16_excluded {H D E : List Mask} (h : BBPhysical 24 3 1 16 H D E) : False := by
  apply w1_all _ _ _ h
  · intro K L hp he
    exact PaschW1Cut73.cap_73_3073 hp (by decide) (fromE hp he)
  · intro K L hp he
    exact PaschW1S193.exclude_193_3073 hp (fromE hp he)
  · intro K L hp he
    exact W1D193B.excludeD193F3080 hp (fromE hp he)

#print axioms bb_w1_v16_excluded
end ShanDenseSemantics.PaschW1V16
