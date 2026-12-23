import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow158 : testRightFast [6,24] = true := by decide
theorem row158 : testRight [6,24] = true := fast_right_sound _ fastrow158
end OML.ShanR9A0
