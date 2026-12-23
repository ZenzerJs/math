import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow218 : testRightFast [36,80] = true := by decide
theorem row218 : testRight [36,80] = true := fast_right_sound _ fastrow218
end OML.ShanR9A0
