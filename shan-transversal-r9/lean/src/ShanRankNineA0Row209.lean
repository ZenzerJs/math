import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow209 : testRightFast [12,80] = true := by decide
theorem row209 : testRight [12,80] = true := fast_right_sound _ fastrow209
end OML.ShanR9A0
