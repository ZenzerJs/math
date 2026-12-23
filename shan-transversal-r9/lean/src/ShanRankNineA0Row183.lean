import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow183 : testRightFast [18,68,40] = true := by decide
theorem row183 : testRight [18,68,40] = true := fast_right_sound _ fastrow183
end OML.ShanR9A0
