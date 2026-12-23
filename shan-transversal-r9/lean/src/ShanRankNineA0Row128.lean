import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow128 : testRightFast [33,24] = true := by decide
theorem row128 : testRight [33,24] = true := fast_right_sound _ fastrow128
end OML.ShanR9A0
