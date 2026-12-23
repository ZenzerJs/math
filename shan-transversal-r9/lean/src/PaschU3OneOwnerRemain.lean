import PaschU3TwoOwnersRemain
import P033Join
namespace ShanDenseSemantics.PaschU3OneOwnerRemain
open ShanDenseSearch PaschU3Norm

theorem reduce_24_3_3_14_to_003 {H D E : List Mask}
    (h : BBPhysical 24 3 3 14 H D E) :
    ∃ K E', BBPhysical 24 3 3 14 K [193] E' ∧ owners 3 ⊆ K := by
  obtain ⟨c,hc,K,E',hp,ho⟩ := PaschU3TwoOwnersRemain.reduce_24_3_3_14_to_two h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact False.elim (Pasch033.exclude033 hp (ho (by decide)) (ho (by decide)) (ho (by decide)))
  · exact ⟨K,E',hp,ho⟩
#print axioms reduce_24_3_3_14_to_003
end ShanDenseSemantics.PaschU3OneOwnerRemain
