import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow201 : testRightFast [66,20,40] = true := by decide
theorem row201 : testRight [66,20,40] = true := fast_right_sound _ fastrow201
end OML.ShanR9A0
