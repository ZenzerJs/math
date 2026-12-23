import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow124 : testRightFast [33,20] = true := by decide
theorem row124 : testRight [33,20] = true := fast_right_sound _ fastrow124
end OML.ShanR9A0
