import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow187 : testRightFast [34] = true := by decide
theorem row187 : testRight [34] = true := fast_right_sound _ fastrow187
end OML.ShanR9A0
