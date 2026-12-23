import B50NumericRow200_00
import B50NumericRow200_01
import B50NumericRow200_02
import B50NumericRow200_03
import B50NumericRow200_04
import B50NumericRow200_05
import B50NumericRow200_06
import B50NumericRow200_07
import B50NumericRow200_08
import B50NumericRow200_09
import B50NumericRow200_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row200 : testRight13 [66,20] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf200_0,leaf200_1,leaf200_2,leaf200_3,leaf200_4,leaf200_5,leaf200_6,leaf200_7,leaf200_8,leaf200_9,leaf200_10]
end OML.ShanR9A0.B50
