import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow184 : testRightFast [18,40] = true := by decide
theorem row184 : testRight [18,40] = true := fast_right_sound _ fastrow184
end OML.ShanR9A0
