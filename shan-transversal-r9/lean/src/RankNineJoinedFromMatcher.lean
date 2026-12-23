import FourQuadOriginalComplete

namespace ShanRankNineArithmetic

/-- Four-star is discharged; the remaining unconditional Dense14 statement is explicit. -/
theorem rank_nine_coefficient_of_dense14_checked_four
    (matcher : B51Geometry.Dense14Matcher)
    (H : Hypergraph) (t : Nat) (hv : H.Valid) (ht : H.Tau t) :
    10 * t ≤ H.n + H.m :=
  rank_nine_coefficient_of_no_four_and_dense14 matcher
    B51Geometry.FourOriginal.original_four_gate_for_coefficient H t hv ht

#check (rank_nine_coefficient_of_dense14_checked_four :
  B51Geometry.Dense14Matcher →
  ∀ (H : Hypergraph) (t : Nat), H.Valid → H.Tau t → 10 * t ≤ H.n + H.m)
#print rank_nine_coefficient_of_dense14_checked_four
#print axioms rank_nine_coefficient_of_dense14_checked_four
end ShanRankNineArithmetic
