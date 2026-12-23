import B50NumericRow100_00
import B50NumericRow100_01
import B50NumericRow100_02
import B50NumericRow100_03
import B50NumericRow100_04
import B50NumericRow100_05
import B50NumericRow100_06
import B50NumericRow100_07
import B50NumericRow100_08
import B50NumericRow100_09
import B50NumericRow100_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row100 : testRight13 [17,68] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf100_0,leaf100_1,leaf100_2,leaf100_3,leaf100_4,leaf100_5,leaf100_6,leaf100_7,leaf100_8,leaf100_9,leaf100_10]
end OML.ShanR9A0.B50
