import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow216 : testRightFast [36,24] = true := by decide
theorem row216 : testRight [36,24] = true := fast_right_sound _ fastrow216
end OML.ShanR9A0
