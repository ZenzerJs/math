import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow220 : testRightFast [68,24] = true := by decide
theorem row220 : testRight [68,24] = true := fast_right_sound _ fastrow220
end OML.ShanR9A0
