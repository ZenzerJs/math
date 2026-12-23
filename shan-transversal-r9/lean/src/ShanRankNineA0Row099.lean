import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow99 : testRightFast [17,36,72] = true := by decide
theorem row99 : testRight [17,36,72] = true := fast_right_sound _ fastrow99
end OML.ShanR9A0
