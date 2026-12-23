import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow130 : testRightFast [33,80] = true := by decide
theorem row130 : testRight [33,80] = true := fast_right_sound _ fastrow130
end OML.ShanR9A0
