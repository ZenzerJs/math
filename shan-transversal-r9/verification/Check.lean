import RankNineCoefficientFinal22
open ShanRankNineArithmetic
#print ShanRankNineArithmetic.ProofLink.Coefficient
#check fun (H : Hypergraph) (t : Nat) (v : H.Valid) (h : H.Tau t) =>
  (ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient H t v h :
    10 * t ≤ H.n + H.m)
example : ∀ (H : Hypergraph) (t : Nat), H.Valid → H.Tau t → 10*t ≤ H.n + H.m :=
  ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient
#print axioms ShanRankNineArithmetic.AcceptanceAudit.rank_nine_coefficient
