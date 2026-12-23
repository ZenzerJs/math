import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow222 : testRightFast [68,48] = true := by decide
theorem row222 : testRight [68,48] = true := fast_right_sound _ fastrow222
end OML.ShanR9A0
