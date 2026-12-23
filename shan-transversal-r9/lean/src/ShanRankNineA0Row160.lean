import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow160 : testRightFast [6,40] = true := by decide
theorem row160 : testRight [6,40] = true := fast_right_sound _ fastrow160
end OML.ShanR9A0
