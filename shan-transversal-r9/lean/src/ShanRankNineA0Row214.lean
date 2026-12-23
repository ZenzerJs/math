import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow214 : testRightFast [20,96] = true := by decide
theorem row214 : testRight [20,96] = true := fast_right_sound _ fastrow214
end OML.ShanR9A0
