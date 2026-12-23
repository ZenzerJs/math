import RankNineCoefficientFinal22
set_option autoImplicit false
namespace OpenMathLabIndependentReadback
open ShanRankNineArithmetic
-- These are the only two assumptions about a hypergraph. No finite-row premise,
-- certificate, matching oracle, or asserted degree property belongs in this type.
example : ∀ (H : Hypergraph) (t : Nat),
    H.Valid → H.Tau t → 10 * t ≤ H.n + H.m :=
  ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient
#check (ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient :
  ∀ (H : Hypergraph) (t : Nat), H.Valid → H.Tau t → 10 * t ≤ H.n + H.m)
#print axioms ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient
end OpenMathLabIndependentReadback
