import M2424SharedActiveCover
import M2524Negative00
import M2524Negative01
import M2524Negative02
import M2524Negative03
import M2524Negative04
import M2524Negative05
import M2524Negative06
import M2524Negative07
import M2524Negative08
import M2524Negative09
import M2524Negative10
import M2524Negative11
import M2524Negative12
import M2524Negative13
import M2524Negative14
import M2524Negative15
import M2524Negative16
import M2524Negative17
import M2524Negative18
import M2524Negative19
import M2524Negative20
import M2524Negative21
import M2524Negative22
import M2524Negative23
import M2524Negative24
import M2524Negative25
import M2524Negative26
import M2524Negative27
import M2524Negative28
import M2524Negative29
import M2524Negative30
import M2524Negative31
import M2524Negative32
import M2524Negative33
import M2524Negative34
import M2524Negative35
import M2524Negative36
namespace ShanDenseSemantics.FanoMinus.M2524
open ShanDenseSearch
theorem exact_active_suffix_negative : prefixOrbitEval 5 25 2 4 M2424Census.activeLiteral = false := by
  rw [exact_literal]
  change localLiteral.any eval25 = false
  simp only [localLiteral,List.any_cons,List.any_nil,neg00,neg01,neg02,neg03,neg04,neg05,neg06,neg07,neg08,neg09,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,neg22,neg23,neg24,neg25,neg26,neg27,neg28,neg29,neg30,neg31,neg32,neg33,neg34,neg35,neg36,Bool.false_or]

theorem five_row_25_2_4_semantic : ¬MinusRowRealizable 5 25 2 4 :=
  M2424Census.semantic_of_shared_suffix (exact_active_suffix_negative)
#print axioms exact_active_suffix_negative
#print axioms five_row_25_2_4_semantic
end ShanDenseSemantics.FanoMinus.M2524
