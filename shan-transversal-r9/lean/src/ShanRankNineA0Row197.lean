import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow197 : testRightFast [66] = true := by decide
theorem row197 : testRight [66] = true := fast_right_sound _ fastrow197
end OML.ShanR9A0
