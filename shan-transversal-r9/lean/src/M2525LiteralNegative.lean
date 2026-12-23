import M2525LiteralNeg00
import M2525LiteralNeg01
import M2525LiteralNeg02
import M2525LiteralNeg03
import M2525LiteralNeg04
import M2525LiteralNeg05
import M2525LiteralNeg06
import M2525LiteralNeg07
import M2525LiteralNeg08
import M2525LiteralNeg09
import M2525LiteralNeg10
import M2525LiteralNeg11
import M2525LiteralNeg12
import M2525LiteralNeg13
import M2525LiteralNeg14
import M2525LiteralNeg15
import M2525LiteralNeg16
import M2525LiteralNeg17
import M2525LiteralNeg18
import M2525LiteralNeg19
import M2525LiteralNeg20
import M2525LiteralNeg21
import M2525LiteralNeg22
import M2525LiteralNeg23
import M2525LiteralNeg24
import M2525LiteralNeg25
import M2525LiteralNeg26
import M2525LiteralNeg27
namespace ShanDenseSemantics.FanoMinus.M2525Literal
open ShanDenseSearch
/-- All negatives on the literal list. Identifying this with a
    complete orbit cover is a separate obligation. -/
theorem literal_prefix_eval_25_2_5 : prefixOrbitEval 5 25 2 5 activeCandidates = false := by
  change (activeCandidates.any eval25) = false
  simp only [activeCandidates,List.any_cons,List.any_nil,neg00,neg01,neg02,neg03,neg04,neg05,neg06,neg07,neg08,neg09,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,Bool.false_or]
#print axioms literal_prefix_eval_25_2_5
end ShanDenseSemantics.FanoMinus.M2525Literal
