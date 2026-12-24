import AllOrderAssembly
import ThirdJumpUnconditional
import SecondJumpUnconditional

namespace AllOrderUnconditional
open SmallExact TreeUpperRestriction GeneralForest.Tree AllOrderAssembly

/-- The finite spanning-tree extremal value for 13 colors, at every order from 3 onward.
    This theorem assumes no mathematical premises beyond standard Lean foundations. -/
theorem exact_thirteen (n : Nat) (hn : 3≤n) : Exact n (F n) := by
  by_cases hsmall : n<14
  · have hm := (show ∀ m : Fin 14, 3≤m.val→m.val∈SmallExact.supported from by decide) ⟨n,hsmall⟩ hn
    exact SmallExact.exact_supported n hm
  · have hn14 : 14≤n := by omega
    obtain ⟨h,b,s,hh,hs,hm,hF⟩ := preceding_jump n hn14
    have hb : b=0∨b=1∨b=2∨b=3 := by omega
    have he : Exact (13*h+s) (4*h+b.val) := by
      rcases hb with rfl|rfl|rfl|rfl
      · change s=1 at hs
        subst s
        exact GeneralJumpScalar.first_exact h hh
      · change s=3 at hs
        subst s
        by_cases h1 : h=1
        · subst h
          exact FullBlocks.exact16
        · exact SecondJumpUnconditional.second_exact h (by omega)
      · change s=6 at hs
        subst s
        exact ThirdJumpGeneral.third_exact_unconditional h hh
      · change s=10 at hs
        subst s
        exact GeneralJumpScalar.fourth_exact h
    exact hF ▸ lift_exact (13*h+s) n (4*h+b.val) (by omega) hn hm (by omega) hF he

/-- The two-vertex problem has value one, rather than F(2). -/
theorem exact_thirteen_two : Exact 2 1 := SmallExact.exact2

/-- Formula with the exceptional n=2 case included. -/
def formula (n : Nat) : Nat :=
  if n=2 then 1 else
  4*(n/13)+(if 1≤n%13 then 1 else 0)+(if 3≤n%13 then 1 else 0)+
    (if 6≤n%13 then 1 else 0)+(if 10≤n%13 then 1 else 0)-1

theorem exact_formula (n : Nat) (hn : 2≤n) : Exact n (formula n) := by
  by_cases he:n=2
  · subst n
    exact exact_thirteen_two
  · have h3:3≤n := by omega
    simpa [formula,he,F] using exact_thirteen n h3

/-- Literal graph-coloring and spanning-tree theorem, unfolding Exact and formula. -/
theorem literal_exact_thirteen (n : Nat) (hn : 2≤n) :
    let t := if n=2 then 1 else
      4*(n/13)+(if 1≤n%13 then 1 else 0)+(if 3≤n%13 then 1 else 0)+
        (if 6≤n%13 then 1 else 0)+(if 10≤n%13 then 1 else 0)-1
    (∀ colour : Colouring n 13, SymmetricColouring colour →
      ∃ c : Fin 13, ∃ R : Fin n → Fin n → Prop, GraphTree R ∧ t ≤ graphColourEdges colour c R) ∧
    (∃ colour : Colouring n 13, SymmetricColouring colour ∧
      ∀ c : Fin 13, ∀ R : Fin n → Fin n → Prop, GraphTree R → graphColourEdges colour c R ≤ t) :=
  exact_formula n hn

#print axioms exact_thirteen
#print axioms exact_thirteen_two
#print axioms exact_formula
#print axioms literal_exact_thirteen
end AllOrderUnconditional
