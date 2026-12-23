import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow212 : testRightFast [20,40] = true := by decide
theorem row212 : testRight [20,40] = true := fast_right_sound _ fastrow212
end OML.ShanR9A0
