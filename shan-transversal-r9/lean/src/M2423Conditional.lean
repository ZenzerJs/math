import M2423LiteralNeg00
import M2423LiteralNeg01
import M2423LiteralNeg05
import M2423LiteralNeg07
import M2423LiteralNeg08
import M2423LiteralNeg09
import M2423LiteralNeg11
import M2423LiteralNeg12
import M2423LiteralNeg13
import M2423LiteralNeg14
import M2423LiteralNeg16
import M2423LiteralNeg18
import M2423LiteralNeg19
import M2423LiteralNeg20
import M2423LiteralNeg21
import M2523ActiveExact
import M2523FullCover
import ShanDenseFiveSemantic

namespace ShanDenseSemantics.FanoMinus.M2423
open M2523 M2423Literal

/-- Seven of the 22 m24 suffixes remain after today's bounded raw checks. -/
def uncheckedSuffixes : List (List Mask) := [lit2,lit3,lit4,lit6,lit10,lit15,lit17]

theorem uncheckedSuffixes_length : uncheckedSuffixes.length = 7 := rfl

theorem literal_negative_of_seven_suffixes
    (rest : ∀ B ∈ uncheckedSuffixes, eval24 B = false) :
    prefixOrbitEval 5 24 2 3 activeLiteral = false := by
  have h2 : eval24 lit2 = false := rest _ (by decide +kernel)
  have h3 : eval24 lit3 = false := rest _ (by decide +kernel)
  have h4 : eval24 lit4 = false := rest _ (by decide +kernel)
  have h6 : eval24 lit6 = false := rest _ (by decide +kernel)
  have h10 : eval24 lit10 = false := rest _ (by decide +kernel)
  have h15 : eval24 lit15 = false := rest _ (by decide +kernel)
  have h17 : eval24 lit17 = false := rest _ (by decide +kernel)
  change (activeLiteral.any eval24) = false
  simp only [activeLiteral,List.any_cons,List.any_nil,neg00,neg01,neg05,neg07,neg08,neg09,neg11,neg12,neg13,neg14,neg16,neg18,neg19,neg20,neg21,h2,h3,h4,h6,h10,h15,h17,Bool.false_or]

/-- All checked orbit coverage/pruning is reused. This implication is not
    an unconditional exclusion: the seven listed suffixes are premises. -/
theorem semantic_24_2_3_of_seven_suffixes
    (rest : ∀ B ∈ uncheckedSuffixes, eval24 B = false) :
    ¬MinusRowRealizable 5 24 2 3 := by
  apply semantic_of_prefix_false_no_four (cover_5_2_prune_active full_cover)
  change prefixOrbitEval 5 24 2 3 active = false
  rw [active_exact]
  exact literal_negative_of_seven_suffixes rest

#print axioms literal_negative_of_seven_suffixes
#print axioms semantic_24_2_3_of_seven_suffixes
end ShanDenseSemantics.FanoMinus.M2423
