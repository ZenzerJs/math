import ShanRankNineA0Core
namespace OML.ShanR9A0
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem fastrow227 : testRightFast [72] = true := by decide
theorem row227 : testRight [72] = true := fast_right_sound _ fastrow227
end OML.ShanR9A0
