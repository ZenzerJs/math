import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow203 : testRightFast [66,36,24] = true := by decide
theorem row203 : testRight [66,36,24] = true := fast_right_sound _ fastrow203
end OML.ShanR9A0
