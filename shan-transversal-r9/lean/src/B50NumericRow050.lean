import B50NumericRow050_00
import B50NumericRow050_01
import B50NumericRow050_02
import B50NumericRow050_03
import B50NumericRow050_04
import B50NumericRow050_05
import B50NumericRow050_06
import B50NumericRow050_07
import B50NumericRow050_08
import B50NumericRow050_09
import B50NumericRow050_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row50 : testRight13 [5,48] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf50_0,leaf50_1,leaf50_2,leaf50_3,leaf50_4,leaf50_5,leaf50_6,leaf50_7,leaf50_8,leaf50_9,leaf50_10]
end OML.ShanR9A0.B50
