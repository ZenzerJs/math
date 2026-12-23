import PaschFinalTwoJoins
import PaschW1Exclude733073
import W2DBFinal
import W2B4616Join
namespace ShanDenseSemantics.PaschW2V16
open ShanDenseSearch PaschFinalTwoJoins

private theorem fromE {m u w v d : Nat} {H E : List Mask} (h : BBPhysical m u w v H [d] E)
    {r : Mask} {pa : List Mask} (he : (E.filter (hasTwoOn paschF)).Perm pa) (hr : r ∈ pa) : r ∈ H :=
  h.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr hr)).1)

theorem bb_w2_v16_excluded {H D E : List Mask} (h : BBPhysical 25 3 2 16 H D E) : False := by
  apply w2_all _ _ _ h
  · intro K L hp he
    exact PaschW1Cut73.cap_73_3073 hp (by decide) (fromE hp he (by decide))
  · intro K L hp he
    exact D193b.excluded hp (fromE hp he (by decide)) (fromE hp he (by decide)) (by decide)
  · intro K L hp he
    exact PaschW2B4616.exclude16 hp (by decide) he
#print axioms bb_w2_v16_excluded
end ShanDenseSemantics.PaschW2V16
