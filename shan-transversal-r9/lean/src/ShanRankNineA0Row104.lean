import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow104 : testRightFast [17,96] = true := by decide
theorem row104 : testRight [17,96] = true := fast_right_sound _ fastrow104
end OML.ShanR9A0
