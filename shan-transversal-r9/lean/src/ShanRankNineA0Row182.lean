import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow182 : testRightFast [18,68] = true := by decide
theorem row182 : testRight [18,68] = true := fast_right_sound _ fastrow182
end OML.ShanR9A0
