import BBDense14Witness
namespace ShanDenseSemantics.PaschRowsRestJoin
open ShanDenseSearch
abbrev Closed (m u w v : Nat) : Prop :=
  ∀ {H D E : List Mask}, BBPhysical m u w v H D E → False
theorem assemble
    (cap15 : ∀ {m w v : Nat} {H D E : List Mask}, BBPhysical m 2 w v H D E → v ≤ 15)
    (a : Closed 24 2 3 15) (b : Closed 24 3 1 16)
    (c : Closed 24 3 2 15) (d : Closed 24 3 3 14) (e : Closed 25 3 2 16) :
    BBRows bbRest := by
  intro m u w v hm H D E h
  simp only [bbRest, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals first | exact a h | exact b h | exact c h | exact d h | exact e h | have := cap15 h; omega
#print axioms assemble
end ShanDenseSemantics.PaschRowsRestJoin
