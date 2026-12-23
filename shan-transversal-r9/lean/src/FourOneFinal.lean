import FourOne26
import FQOrbitOneComplete
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne

/-- The canonical single-triple anchor model is impossible; the other canonical t3=4 models are not inputs or conclusions. -/
theorem four_one_canonical_excluded {rs : List (List Nat)} :
    ¬ AnchorSpec [14,19,37,73] rs := by
  intro h
  have hnorm : AnchorSpec FQOrbitOne.canon rs := h
  obtain ⟨R,hR,ss,hs,_,hu⟩ := FQOrbitOne.normalized hnorm
  have hr : R ∈ partnerRosters := by
    change R ∈ FQOrbitOne.reps
    exact hR
  apply pinned_26 hs hr
  intro i hi
  exact hu _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

open LoFaroGeometry B50Common RainbowB49

/-- An actual t3=4 witness of the original exceptional four-star configuration can now
    realize only the pencil or Pasch literal residual model. -/
theorem t3_four_remaining_models {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q)
    (hQ4 : Q.length=4) (hCount : degreeCountOn (clear H Q) (clear H Q).vertices 3 = 4) :
    let K := clear H Q
    ∃ V : List (List Nat), V.Perm K.edges ∧ ∃ c,
      (c = [7,25,97,385] ∨ c = [7,25,42,52]) ∧
      (physicalMaskList K V).Perm c ∧ ∃ a∈Q,
      AnchorSpec c ((H.star a).map (traceRow K V)) := by
  obtain ⟨V,hV,c,hc,hP,a,ha,hs⟩ := anchor_456_physical hH ht hm hd hQ hQ4 hCount
    (Or.inl rfl)
  have cshape : c∈[[7,25,97,385],[14,19,37,73],[7,25,42,52]] := hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cshape
  rcases cshape with cp|cs|cf
  · exact ⟨V,hV,c,.inl cp,hP,a,ha,hs⟩
  · exact False.elim (four_one_canonical_excluded (cs ▸ hs))
  · exact ⟨V,hV,c,.inr cf,hP,a,ha,hs⟩

#print axioms t3_four_remaining_models
#print four_one_canonical_excluded
#print axioms four_one_canonical_excluded
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
