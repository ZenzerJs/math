import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow186 : testRightFast [18,96] = true := by decide
theorem row186 : testRight [18,96] = true := fast_right_sound _ fastrow186
end OML.ShanR9A0
