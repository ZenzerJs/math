import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow167 : testRightFast [10] = true := by decide
theorem row167 : testRight [10] = true := fast_right_sound _ fastrow167
end OML.ShanR9A0
