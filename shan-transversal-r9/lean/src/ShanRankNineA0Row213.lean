import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow213 : testRightFast [20,72] = true := by decide
theorem row213 : testRight [20,72] = true := fast_right_sound _ fastrow213
end OML.ShanR9A0
