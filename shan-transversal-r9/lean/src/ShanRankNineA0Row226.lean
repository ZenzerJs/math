import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow226 : testRightFast [40,80] = true := by decide
theorem row226 : testRight [40,80] = true := fast_right_sound _ fastrow226
end OML.ShanR9A0
