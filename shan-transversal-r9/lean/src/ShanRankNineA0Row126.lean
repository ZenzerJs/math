import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow126 : testRightFast [33,68] = true := by decide
theorem row126 : testRight [33,68] = true := fast_right_sound _ fastrow126
end OML.ShanR9A0
