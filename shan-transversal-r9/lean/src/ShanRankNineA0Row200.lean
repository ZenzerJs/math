import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow200 : testRightFast [66,20] = true := by decide
theorem row200 : testRight [66,20] = true := fast_right_sound _ fastrow200
end OML.ShanR9A0
