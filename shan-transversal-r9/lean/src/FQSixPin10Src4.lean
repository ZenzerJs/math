import FQSixPin10Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.twoTriples 0 2 42 73),.base (.twoTriples 0 2 70 19),.base (.twoTriples 0 2 70 37),.base (.twoTriples 0 2 70 42),.base (.twoTriples 0 2 70 73),.base (.sameBlock 0 3 48),.base (.sameBlock 0 3 96),.base (.sameBlock 0 3 132)]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.sameBlock 0 3 136),.base (.sameBlock 0 3 144),.base (.twoTriples 0 3 28 19),.base (.twoTriples 0 3 28 37),.base (.twoTriples 0 3 28 42),.base (.twoTriples 0 3 28 70),.base (.twoTriples 0 3 42 28),.base (.twoTriples 0 3 42 37)]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.twoTriples 0 3 42 70),.base (.twoTriples 0 3 42 73),.base (.twoTriples 0 3 70 37),.base (.twoTriples 0 3 70 42),.base (.twoTriples 0 3 70 73),.base (.sameBlock 1 2 73),.base (.sameBlock 1 2 96),.base (.sameBlock 1 2 257)]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.sameBlock 1 2 258),.base (.sameBlock 1 2 264),.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 528),.base (.twoTriples 1 2 37 19),.base (.twoTriples 1 2 37 28),.base (.twoTriples 1 2 37 42),.base (.twoTriples 1 2 37 70)]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.twoTriples 1 2 37 73),.base (.twoTriples 1 2 42 19),.base (.twoTriples 1 2 42 28),.base (.twoTriples 1 2 42 37),.base (.twoTriples 1 2 42 70),.base (.twoTriples 1 2 42 73),.base (.twoTriples 1 2 70 19),.base (.twoTriples 1 2 70 28)]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.twoTriples 1 2 70 37),.base (.twoTriples 1 2 70 42),.base (.twoTriples 1 2 70 73),.base (.twoTriples 1 2 73 19),.base (.twoTriples 1 2 73 28),.base (.twoTriples 1 2 73 37),.base (.twoTriples 1 2 73 70),.base (.sameBlock 1 3 96)]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.sameBlock 1 3 129),.base (.sameBlock 1 3 130),.base (.sameBlock 1 3 132),.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 160),.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 528),.base (.twoTriples 1 3 37 19)]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.twoTriples 1 3 37 28),.base (.twoTriples 1 3 37 42),.base (.twoTriples 1 3 37 73),.base (.twoTriples 1 3 42 19),.base (.twoTriples 1 3 42 28),.base (.twoTriples 1 3 42 37),.base (.twoTriples 1 3 42 70),.base (.twoTriples 1 3 42 73)]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin10
