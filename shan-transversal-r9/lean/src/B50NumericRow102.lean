import B50NumericRow102_00
import B50NumericRow102_01
import B50NumericRow102_02
import B50NumericRow102_03
import B50NumericRow102_04
import B50NumericRow102_05
import B50NumericRow102_06
import B50NumericRow102_07
import B50NumericRow102_08
import B50NumericRow102_09
import B50NumericRow102_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row102 : testRight13 [17,40] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf102_0,leaf102_1,leaf102_2,leaf102_3,leaf102_4,leaf102_5,leaf102_6,leaf102_7,leaf102_8,leaf102_9,leaf102_10]
end OML.ShanR9A0.B50
