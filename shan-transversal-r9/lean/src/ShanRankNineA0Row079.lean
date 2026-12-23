import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow79 : testRightFast [17] = true := by decide
theorem row79 : testRight [17] = true := fast_right_sound _ fastrow79
end OML.ShanR9A0
