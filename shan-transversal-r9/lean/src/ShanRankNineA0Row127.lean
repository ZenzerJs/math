import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow127 : testRightFast [33,68,24] = true := by decide
theorem row127 : testRight [33,68,24] = true := fast_right_sound _ fastrow127
end OML.ShanR9A0
