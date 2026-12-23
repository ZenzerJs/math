import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow199 : testRightFast [66,12,48] = true := by decide
theorem row199 : testRight [66,12,48] = true := fast_right_sound _ fastrow199
end OML.ShanR9A0
