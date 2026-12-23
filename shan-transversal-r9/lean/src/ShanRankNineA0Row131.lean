import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow131 : testRightFast [65] = true := by decide
theorem row131 : testRight [65] = true := fast_right_sound _ fastrow131
end OML.ShanR9A0
