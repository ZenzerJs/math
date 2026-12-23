import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow129 : testRightFast [33,72] = true := by decide
theorem row129 : testRight [33,72] = true := fast_right_sound _ fastrow129
end OML.ShanR9A0
