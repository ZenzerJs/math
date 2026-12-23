import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow204 : testRightFast [66,24] = true := by decide
theorem row204 : testRight [66,24] = true := fast_right_sound _ fastrow204
end OML.ShanR9A0
