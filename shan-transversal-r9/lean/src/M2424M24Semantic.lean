import M2424M24Suffix0
import M2424M24Suffix1
import M2424M24Suffix2
import M2424M24Suffix3
import M2424M24Suffix4
import M2424M24Suffix5
import M2424M24Suffix6
import M2424M24Suffix7
import M2424M24Suffix8
import M2424M24Suffix9
import M2424M24Suffix10
import M2424M24Suffix11
import M2424M24Suffix12
import M2424M24Suffix13
import M2424M24Suffix14
import M2424M24Suffix15
import M2424M24Suffix16
import M2424M24Suffix17
import M2424M24Suffix18
import M2424M24Suffix19
import M2424M24Suffix20
import M2424M24Suffix21
import M2424M24Suffix22
import M2424M24Suffix23
import M2424M24Suffix24
import M2424M24Suffix25
import M2424M24Suffix26
import M2424M24Suffix27
import M2424M24Suffix28
import M2424M24Suffix29
import M2424M24Suffix30
import M2424M24Suffix31
import M2424M24Suffix32
import M2424M24Suffix33
import M2424M24Suffix34
import M2424M24Suffix35
import M2424M24Suffix36
namespace ShanDenseSemantics.FanoMinus.M2424M24
open ShanDenseSearch M2424Census
theorem suffixes_24_2_4_false : prefixOrbitEval 5 24 2 4 activeLiteral = false := by
  change activeLiteral.any suffixEval = false
  rw [literals_pin]
  simp only [List.any_cons,List.any_nil,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,neg36,Bool.false_or]

theorem semantic_24_2_4 : ¬MinusRowRealizable 5 24 2 4 :=
  semantic_of_shared_suffix suffixes_24_2_4_false
#print axioms suffixes_24_2_4_false
#print axioms semantic_24_2_4
end ShanDenseSemantics.FanoMinus.M2424M24
