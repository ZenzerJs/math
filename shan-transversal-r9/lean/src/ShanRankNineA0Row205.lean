import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow205 : testRightFast [66,40] = true := by decide
theorem row205 : testRight [66,40] = true := fast_right_sound _ fastrow205
end OML.ShanR9A0
