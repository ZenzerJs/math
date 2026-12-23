import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow136 : testRightFast [65,10] = true := by decide
theorem row136 : testRight [65,10] = true := fast_right_sound _ fastrow136
end OML.ShanR9A0
