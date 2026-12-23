import M2422Negative0
import M2422Negative1
import M2422Negative2
import M2422Negative3
import M2422Negative4
import M2422Negative5
import M2422Negative6
import M2422Negative7
import M2422Negative8
import M2422Negative9
import M2422Negative10
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem literal_negative : prefixOrbitEval 5 24 2 2 activeLiteral = false := by
  change activeLiteral.any eval24 = false
  simp only [activeLiteral,List.any_cons,List.any_nil,neg0,neg1,neg2,neg3,neg4,neg5,neg6,neg7,neg8,neg9,neg10,Bool.false_or]
#print axioms literal_negative
end ShanDenseSemantics.FanoMinus.M2422
