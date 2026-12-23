import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow221 : testRightFast [68,40] = true := by decide
theorem row221 : testRight [68,40] = true := fast_right_sound _ fastrow221
end OML.ShanR9A0
