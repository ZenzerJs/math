import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow217 : testRightFast [36,72] = true := by decide
theorem row217 : testRight [36,72] = true := fast_right_sound _ fastrow217
end OML.ShanR9A0
