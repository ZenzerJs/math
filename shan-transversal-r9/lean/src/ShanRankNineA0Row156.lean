import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow156 : testRightFast [65,48] = true := by decide
theorem row156 : testRight [65,48] = true := fast_right_sound _ fastrow156
end OML.ShanR9A0
