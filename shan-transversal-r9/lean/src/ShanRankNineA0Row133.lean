import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow133 : testRightFast [65,6,24] = true := by decide
theorem row133 : testRight [65,6,24] = true := fast_right_sound _ fastrow133
end OML.ShanR9A0
