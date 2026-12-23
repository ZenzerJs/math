import B50NumericRow130_00
import B50NumericRow130_01
import B50NumericRow130_02
import B50NumericRow130_03
import B50NumericRow130_04
import B50NumericRow130_05
import B50NumericRow130_06
import B50NumericRow130_07
import B50NumericRow130_08
import B50NumericRow130_09
import B50NumericRow130_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row130 : testRight13 [33,80] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf130_0,leaf130_1,leaf130_2,leaf130_3,leaf130_4,leaf130_5,leaf130_6,leaf130_7,leaf130_8,leaf130_9,leaf130_10]
end OML.ShanR9A0.B50
