import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow134 : testRightFast [65,6,40] = true := by decide
theorem row134 : testRight [65,6,40] = true := fast_right_sound _ fastrow134
end OML.ShanR9A0
