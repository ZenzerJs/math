import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow105 : testRightFast [33] = true := by decide
theorem row105 : testRight [33] = true := fast_right_sound _ fastrow105
end OML.ShanR9A0
