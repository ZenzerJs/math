import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow195 : testRightFast [34,72] = true := by decide
theorem row195 : testRight [34,72] = true := fast_right_sound _ fastrow195
end OML.ShanR9A0
