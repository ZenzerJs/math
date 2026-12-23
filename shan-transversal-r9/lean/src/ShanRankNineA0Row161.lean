import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow161 : testRightFast [6,40,80] = true := by decide
theorem row161 : testRight [6,40,80] = true := fast_right_sound _ fastrow161
end OML.ShanR9A0
