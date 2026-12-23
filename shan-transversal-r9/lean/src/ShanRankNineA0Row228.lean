import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow228 : testRightFast [72,48] = true := by decide
theorem row228 : testRight [72,48] = true := fast_right_sound _ fastrow228
end OML.ShanR9A0
