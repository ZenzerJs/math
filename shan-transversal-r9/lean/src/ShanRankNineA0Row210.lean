import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow210 : testRightFast [12,96] = true := by decide
theorem row210 : testRight [12,96] = true := fast_right_sound _ fastrow210
end OML.ShanR9A0
