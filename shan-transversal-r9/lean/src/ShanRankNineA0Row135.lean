import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow135 : testRightFast [65,6,48] = true := by decide
theorem row135 : testRight [65,6,48] = true := fast_right_sound _ fastrow135
end OML.ShanR9A0
