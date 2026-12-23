import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow225 : testRightFast [40] = true := by decide
theorem row225 : testRight [40] = true := fast_right_sound _ fastrow225
end OML.ShanR9A0
