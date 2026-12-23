import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow223 : testRightFast [24] = true := by decide
theorem row223 : testRight [24] = true := fast_right_sound _ fastrow223
end OML.ShanR9A0
