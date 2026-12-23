import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow188 : testRightFast [34,12] = true := by decide
theorem row188 : testRight [34,12] = true := fast_right_sound _ fastrow188
end OML.ShanR9A0
