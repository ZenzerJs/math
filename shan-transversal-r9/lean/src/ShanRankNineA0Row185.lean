import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow185 : testRightFast [18,72] = true := by decide
theorem row185 : testRight [18,72] = true := fast_right_sound _ fastrow185
end OML.ShanR9A0
