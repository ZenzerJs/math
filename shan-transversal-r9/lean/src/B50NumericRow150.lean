import B50NumericRow150_00
import B50NumericRow150_01
import B50NumericRow150_02
import B50NumericRow150_03
import B50NumericRow150_04
import B50NumericRow150_05
import B50NumericRow150_06
import B50NumericRow150_07
import B50NumericRow150_08
import B50NumericRow150_09
import B50NumericRow150_10
namespace OML.ShanR9A0.B50
open List
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem row150 : testRight13 [65,20] = true := by
  apply from_left13
  simp only [leftTails,List.all_cons,List.all_nil,Bool.true_and,leaf150_0,leaf150_1,leaf150_2,leaf150_3,leaf150_4,leaf150_5,leaf150_6,leaf150_7,leaf150_8,leaf150_9,leaf150_10]
end OML.ShanR9A0.B50
