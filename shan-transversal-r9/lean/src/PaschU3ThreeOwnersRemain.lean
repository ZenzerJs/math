import PaschU3FiveOwners
import Paschx193_000
import Paschx193_034

namespace ShanDenseSemantics.PaschU3ThreeOwnersRemain
open ShanDenseSearch PaschU3Norm

theorem reduce_24_3_3_14_to_three {H D E : List Mask}
    (h : BBPhysical 24 3 3 14 H D E) :
    ∃ c ∈ ([219,27,3] : List Nat),
      ∃ K E', BBPhysical 24 3 3 14 K [193] E' ∧ owners c ⊆ K := by
  obtain ⟨c,hc,K,E',hp,ho⟩ := PaschU3FiveOwners.reduce_24_3_3_14_to_five h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (PaschSplitCut.excludex193_034 hp (ho (by decide)) (ho (by decide)) (ho (by decide)))
  · exact ⟨219, Or.inl rfl, K,E',hp,ho⟩
  · exact ⟨27, Or.inr (Or.inl rfl), K,E',hp,ho⟩
  · exact ⟨3, Or.inr (Or.inr rfl), K,E',hp,ho⟩
  · exact False.elim (PaschSplitCut.excludex193_000 hp (ho (by decide)) (ho (by decide)) (ho (by decide)))

#print axioms reduce_24_3_3_14_to_three
end ShanDenseSemantics.PaschU3ThreeOwnersRemain
