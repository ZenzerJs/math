import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow196 : testRightFast [34,80] = true := by decide
theorem row196 : testRight [34,80] = true := fast_right_sound _ fastrow196
end OML.ShanR9A0
