import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow208 : testRightFast [12,48] = true := by decide
theorem row208 : testRight [12,48] = true := fast_right_sound _ fastrow208
end OML.ShanR9A0
