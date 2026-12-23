import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow132 : testRightFast [65,6] = true := by decide
theorem row132 : testRight [65,6] = true := fast_right_sound _ fastrow132
end OML.ShanR9A0
