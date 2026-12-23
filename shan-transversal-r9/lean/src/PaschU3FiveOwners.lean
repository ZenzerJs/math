import U3NFinal
import PaschU3D73Join

namespace ShanDenseSemantics.PaschU3FiveOwners
open ShanDenseSearch PaschU3Norm

def unpack (c : Nat) : Nat × Nat × Nat := (c/64,(c/8)%8,c%8)

theorem owner_slots_d73 {c : Nat} (hc : c ∈ can18 73) :
    unpack c ∈ PaschU3D73Join.d73Owners := by
  have hn : (can18 73).all (fun x => decide (unpack x ∈ PaschU3D73Join.d73Owners)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hn c hc)

theorem reduce_24_3_3_14_to_five {H D E : List Mask}
    (h : BBPhysical 24 3 3 14 H D E) :
    ∃ c ∈ ([28,219,27,3,0] : List Nat),
      ∃ K E', BBPhysical 24 3 3 14 K [193] E' ∧ owners c ⊆ K := by
  obtain ⟨d, hd,c,hc,K,E',hp,ho⟩ := physical_18 h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact False.elim (PaschU3D73Join.d73_canonical_excluded hp (owner_slots_d73 hc) ho)
  · change c ∈ [220,28,219,27,3,0] at hc
    rcases List.mem_cons.mp hc with rfl | hn
    · exact False.elim (PaschPairCut.exclude334 hp (ho (by decide)) (ho (by decide)) (ho (by decide)))
    · exact ⟨c,hn,K,E',hp,ho⟩

#print axioms reduce_24_3_3_14_to_five
end ShanDenseSemantics.PaschU3FiveOwners
