import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow103 : testRightFast [17,72] = true := by decide
theorem row103 : testRight [17,72] = true := fast_right_sound _ fastrow103
end OML.ShanR9A0
