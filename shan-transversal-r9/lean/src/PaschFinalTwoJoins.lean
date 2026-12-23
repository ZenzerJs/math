import PaschW1Three
import PaschW2BoundsJoin

namespace ShanDenseSemantics.PaschFinalTwoJoins
open ShanDenseSearch

def W1Cut (d r : Nat) : Prop :=
  ∀ {H E : List Mask}, BBPhysical 24 3 1 16 H [d] E →
    E.filter (hasTwoOn paschF) = [r] → False

def W2Cut (d s t : Nat) : Prop :=
  ∀ {H E : List Mask}, BBPhysical 25 3 2 16 H [d] E →
    (E.filter (hasTwoOn paschF)).Perm [s,t] → False

theorem w1_after73 (cut : W1Cut 73 3073) {H D E : List Mask} (h : BBPhysical 24 3 1 16 H D E) :
    ∃ r ∈ ([3073,3080] : List Nat), ∃ K E', BBPhysical 24 3 1 16 K [193] E' ∧
      E'.filter (hasTwoOn paschF) = [r] := by
  obtain ⟨d,hd,r,hr,K,E',hp,hF⟩ := PaschW1Normalize.physical_24_3_1_16_to_three h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change r ∈ [3073] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    subst r
    exact False.elim (cut hp hF)
  · exact ⟨r,hr,K,E',hp,hF⟩

theorem w1_all (cut : W1Cut 73 3073) (cut_a : W1Cut 193 3073) (cut_b : W1Cut 193 3080)
    {H D E : List Mask} (h : BBPhysical 24 3 1 16 H D E) : False := by
  obtain ⟨r,hr,K,E',hp,hF⟩ := w1_after73 cut h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact cut_a hp hF
  · exact cut_b hp hF

theorem w2_after73 (cut : W2Cut 73 3073 4616) {H D E : List Mask} (h : BBPhysical 25 3 2 16 H D E) :
    ∃ r ∈ ([(3073,4609),(3073,4616)] : List (Nat × Nat)), ∃ K E',
      BBPhysical 25 3 2 16 K [193] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  obtain ⟨d,hd,r,hr,K,E',hp,hF⟩ := PaschW2BoundsJoin.reduce16 h (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change r ∈ [(3073,4616)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    subst r
    exact False.elim (cut hp hF)
  · exact ⟨r,hr,K,E',hp,hF⟩

theorem w2_all (cut : W2Cut 73 3073 4616) (cut_a : W2Cut 193 3073 4609) (cut_b : W2Cut 193 3073 4616)
    {H D E : List Mask} (h : BBPhysical 25 3 2 16 H D E) : False := by
  obtain ⟨r,hr,K,E',hp,hF⟩ := w2_after73 cut h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact cut_a hp hF
  · exact cut_b hp hF

#print axioms w1_all
#print axioms w2_all
end ShanDenseSemantics.PaschFinalTwoJoins
