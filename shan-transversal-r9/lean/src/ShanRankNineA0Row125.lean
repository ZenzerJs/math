import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow125 : testRightFast [33,20,72] = true := by decide
theorem row125 : testRight [33,20,72] = true := fast_right_sound _ fastrow125
end OML.ShanR9A0
