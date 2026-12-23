import B50NumericRow128_00
import B50NumericRow128_01
import B50NumericRow128_02
import B50NumericRow128_03
import B50NumericRow128_04
import B50NumericRow128_05
import B50NumericRow128_06
import B50NumericRow128_07
import B50NumericRow128_08
import B50NumericRow128_09
import B50NumericRow128_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row128 : testRight13 [33,24] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf128_0,leaf128_1,leaf128_2,leaf128_3,leaf128_4,leaf128_5,leaf128_6,leaf128_7,leaf128_8,leaf128_9,leaf128_10]
end OML.ShanR9A0.B50
