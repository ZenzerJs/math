import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow100 : testRightFast [17,68] = true := by decide
theorem row100 : testRight [17,68] = true := fast_right_sound _ fastrow100
end OML.ShanR9A0
