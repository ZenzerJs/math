import B50NumericRow180_00
import B50NumericRow180_01
import B50NumericRow180_02
import B50NumericRow180_03
import B50NumericRow180_04
import B50NumericRow180_05
import B50NumericRow180_06
import B50NumericRow180_07
import B50NumericRow180_08
import B50NumericRow180_09
import B50NumericRow180_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row180 : testRight13 [18,36] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf180_0,leaf180_1,leaf180_2,leaf180_3,leaf180_4,leaf180_5,leaf180_6,leaf180_7,leaf180_8,leaf180_9,leaf180_10]
end OML.ShanR9A0.B50
