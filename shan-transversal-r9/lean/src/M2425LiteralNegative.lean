import M2425LiteralNeg00
import M2425LiteralNeg01
import M2425LiteralNeg02
import M2425LiteralNeg03
import M2425LiteralNeg04
import M2425LiteralNeg05
import M2425LiteralNeg06
import M2425LiteralNeg07
import M2425LiteralNeg08
import M2425LiteralNeg09
import M2425LiteralNeg10
import M2425LiteralNeg11
import M2425LiteralNeg12
import M2425LiteralNeg13
import M2425LiteralNeg14
import M2425LiteralNeg15
import M2425LiteralNeg16
import M2425LiteralNeg17
import M2425LiteralNeg18
import M2425LiteralNeg19
import M2425LiteralNeg20
import M2425LiteralNeg21
import M2425LiteralNeg22
import M2425LiteralNeg23
import M2425LiteralNeg24
import M2425LiteralNeg25
import M2425LiteralNeg26
import M2425LiteralNeg27
namespace ShanDenseSemantics.FanoMinus.M2425Literal
open ShanDenseSearch M2525Literal
/-- Strict negative suffix evaluation at 24 edges for all 28 literal entries. -/
theorem literal_prefix_eval_24_2_5 : prefixOrbitEval 5 24 2 5 activeCandidates = false := by
  change (activeCandidates.any eval24) = false
  simp only [activeCandidates,List.any_cons,List.any_nil,neg00,neg01,neg02,neg03,neg04,neg05,neg06,neg07,neg08,neg09,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,Bool.false_or]
#print axioms literal_prefix_eval_24_2_5
end ShanDenseSemantics.FanoMinus.M2425Literal
