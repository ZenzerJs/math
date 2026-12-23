import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow224 : testRightFast [24,96] = true := by decide
theorem row224 : testRight [24,96] = true := fast_right_sound _ fastrow224
end OML.ShanR9A0
