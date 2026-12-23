import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow206 : testRightFast [66,48] = true := by decide
theorem row206 : testRight [66,48] = true := fast_right_sound _ fastrow206
end OML.ShanR9A0
