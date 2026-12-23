import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow198 : testRightFast [66,12] = true := by decide
theorem row198 : testRight [66,12] = true := fast_right_sound _ fastrow198
end OML.ShanR9A0
