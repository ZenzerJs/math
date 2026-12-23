import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow207 : testRightFast [12] = true := by decide
theorem row207 : testRight [12] = true := fast_right_sound _ fastrow207
end OML.ShanR9A0
