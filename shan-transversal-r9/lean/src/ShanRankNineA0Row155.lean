import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow155 : testRightFast [65,40] = true := by decide
theorem row155 : testRight [65,40] = true := fast_right_sound _ fastrow155
end OML.ShanR9A0
