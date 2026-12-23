import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow159 : testRightFast [6,24,96] = true := by decide
theorem row159 : testRight [6,24,96] = true := fast_right_sound _ fastrow159
end OML.ShanR9A0
