import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow157 : testRightFast [6] = true := by decide
theorem row157 : testRight [6] = true := fast_right_sound _ fastrow157
end OML.ShanR9A0
