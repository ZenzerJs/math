import ShanRankNineB50Rows
import ShanRankNineB50Transport

namespace OML.ShanR9A0.B50

/-- The bare-premise thirteen-label B50 finite classifier. -/
theorem finite_b50_classifier (F : List (List (Fin 13)))
    (nd : F.Nodup) (h3 : ∀ e∈F,NTriple e) (lin : Linear F)
    (mnd : ∀ i : Fin 13,3≤F.countP (fun e=>decide (i∈e)))
    (no3 : ¬HasThreeMatching F) : ∃ z L R, DecodedFano13 F z L R :=
  double_fano_of_rows (rows13_of_all normalizedNumericReplay) F nd h3 lin mnd no3

#print axioms finite_b50_classifier
end OML.ShanR9A0.B50
