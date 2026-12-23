import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow101 : testRightFast [17,68,40] = true := by decide
theorem row101 : testRight [17,68,40] = true := fast_right_sound _ fastrow101
end OML.ShanR9A0
