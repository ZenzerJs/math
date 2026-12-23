import FQSixPin7Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.sameRow 3 70 192),.base (.sameRow 3 73 80),.base (.sameRow 3 73 96),.base (.sameRow 3 73 136),.base (.sameRow 3 80 96),.base (.sameRow 3 80 144),.base (.sameRow 3 80 192),.base (.sameRow 3 96 192)]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.sameRow 3 132 136),.base (.sameRow 3 132 144),.base (.sameRow 3 132 160),.base (.sameRow 3 132 192),.base (.sameRow 3 136 160),.base (.sameRow 3 144 160),.base (.sameRow 3 144 192),.base (.sameRow 3 160 192)]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.sameRow 3 260 768),.base (.sameRow 3 264 768),.base (.sameRow 3 272 768),.base (.sameRow 3 288 768),.base (.sameRow 3 320 768),.base (.sameRow 3 384 768),.base (.sameRow 3 516 768),.base (.sameRow 3 520 768)]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.sameRow 3 528 768),.base (.sameRow 3 544 768),.base (.sameRow 3 576 768),.base (.sameBlock 0 1 48),.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 96),.base (.sameBlock 0 1 144),.base (.sameBlock 0 1 160)]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 260),.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 288),.base (.sameBlock 0 1 320),.base (.sameBlock 0 1 384),.base (.twoTriples 0 1 28 37),.base (.twoTriples 0 1 28 73)]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.twoTriples 0 1 42 28),.base (.twoTriples 0 1 42 37),.base (.twoTriples 0 1 42 73),.base (.twoTriples 0 1 70 28),.base (.twoTriples 0 1 70 37),.base (.twoTriples 0 1 70 73),.base (.sameBlock 0 2 48),.base (.sameBlock 0 2 80)]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.sameBlock 0 2 96),.base (.sameBlock 0 2 258),.base (.sameBlock 0 2 260),.base (.sameBlock 0 2 272),.base (.sameBlock 0 2 288),.base (.sameBlock 0 2 320),.base (.twoTriples 0 2 28 19),.base (.twoTriples 0 2 28 37)]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.twoTriples 0 2 28 42),.base (.twoTriples 0 2 42 19),.base (.twoTriples 0 2 42 28),.base (.twoTriples 0 2 42 37),.base (.twoTriples 0 2 42 70),.base (.twoTriples 0 2 42 73),.base (.twoTriples 0 2 70 19),.base (.twoTriples 0 2 70 37)]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin7
