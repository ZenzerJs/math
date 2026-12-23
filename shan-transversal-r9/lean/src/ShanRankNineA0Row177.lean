import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow177 : testRightFast [18] = true := by decide
theorem row177 : testRight [18] = true := fast_right_sound _ fastrow177
end OML.ShanR9A0
