import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow102 : testRightFast [17,40] = true := by decide
theorem row102 : testRight [17,40] = true := fast_right_sound _ fastrow102
end OML.ShanR9A0
