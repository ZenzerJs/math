import PaschU3ThreeOwnersRemain
import Pasch333Physical
namespace ShanDenseSemantics.PaschU3TwoOwnersRemain
open ShanDenseSearch PaschU3Norm

theorem reduce_24_3_3_14_to_two {H D E : List Mask}
    (h : BBPhysical 24 3 3 14 H D E) :
    ∃ c ∈ ([27,3] : List Nat),
      ∃ K E', BBPhysical 24 3 3 14 K [193] E' ∧ owners c ⊆ K := by
  obtain ⟨c,hc,K,E',hp,ho⟩ := PaschU3ThreeOwnersRemain.reduce_24_3_3_14_to_three h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  rcases hc with rfl | rfl | rfl
  · exact False.elim (Pasch333Cert.exclude333 hp (ho (by decide)) (ho (by decide)) (ho (by decide)))
  · exact ⟨27, Or.inl rfl, K,E',hp,ho⟩
  · exact ⟨3, Or.inr rfl, K,E',hp,ho⟩
#print axioms reduce_24_3_3_14_to_two
end ShanDenseSemantics.PaschU3TwoOwnersRemain
