import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow202 : testRightFast [66,36] = true := by decide
theorem row202 : testRight [66,36] = true := fast_right_sound _ fastrow202
end OML.ShanR9A0
