import M2523Negative0
import M2523Negative1
import M2523Negative2
import M2523Negative3
import M2523Negative4
import M2523Negative5
import M2523Negative6
import M2523Negative7
import M2523Negative8
import M2523Negative9
import M2523Negative10
import M2523Negative11
import M2523Negative12
import M2523Negative13
import M2523Negative14
import M2523Negative15
import M2523Negative16
import M2523Negative17
import M2523Negative18
import M2523Negative19
import M2523Negative20
import M2523Negative21
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
theorem literal_negative : prefixOrbitEval 5 25 2 3 activeLiteral = false := by
  change activeLiteral.any eval25 = false
  simp only [activeLiteral,List.any_cons,List.any_nil,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,neg11,neg12,neg13,neg14,neg15,neg16,neg17,neg18,neg19,neg20,neg21,Bool.false_or]
#print axioms literal_negative
end ShanDenseSemantics.FanoMinus.M2523
