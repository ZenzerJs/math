import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow219 : testRightFast [68] = true := by decide
theorem row219 : testRight [68] = true := fast_right_sound _ fastrow219
end OML.ShanR9A0
