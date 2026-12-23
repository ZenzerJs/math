import FiveSortedSrc3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.sameRow 0 544 576),.base (.sameRow 0 544 768),.base (.sameRow 0 576 768),.base (.sameRow 1 13 22),.base (.sameRow 1 13 24),.base (.sameRow 1 13 36),.base (.sameRow 1 13 42),.base (.sameRow 1 13 49)]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.sameRow 1 13 67),.base (.sameRow 1 13 68),.base (.sameRow 1 13 72),.base (.sameRow 1 13 132),.base (.sameRow 1 13 136),.base (.sameRow 1 13 257),.base (.sameRow 1 13 260),.base (.sameRow 1 13 264)]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.sameRow 1 13 513),.base (.sameRow 1 13 516),.base (.sameRow 1 13 520),.base (.sameRow 1 22 24),.base (.sameRow 1 22 36),.base (.sameRow 1 22 42),.base (.sameRow 1 22 49),.base (.sameRow 1 22 67)]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.sameRow 1 22 68),.base (.sameRow 1 22 80),.base (.sameRow 1 22 130),.base (.sameRow 1 22 132),.base (.sameRow 1 22 144),.base (.sameRow 1 22 258),.base (.sameRow 1 22 260),.base (.sameRow 1 22 272)]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.sameRow 1 22 514),.base (.sameRow 1 22 516),.base (.sameRow 1 22 528),.base (.sameRow 1 24 42),.base (.sameRow 1 24 49),.base (.sameRow 1 24 72),.base (.sameRow 1 24 80),.base (.sameRow 1 24 136)]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.sameRow 1 24 144),.base (.sameRow 1 24 264),.base (.sameRow 1 24 272),.base (.sameRow 1 24 520),.base (.sameRow 1 24 528),.base (.sameRow 1 36 42),.base (.sameRow 1 36 49),.base (.sameRow 1 36 68)]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.sameRow 1 36 96),.base (.sameRow 1 36 132),.base (.sameRow 1 36 160),.base (.sameRow 1 36 260),.base (.sameRow 1 36 288),.base (.sameRow 1 36 516),.base (.sameRow 1 36 544),.base (.sameRow 1 42 49)]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.sameRow 1 42 67),.base (.sameRow 1 42 72),.base (.sameRow 1 42 96),.base (.sameRow 1 42 130),.base (.sameRow 1 42 136),.base (.sameRow 1 42 160),.base (.sameRow 1 42 258),.base (.sameRow 1 42 264)]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FiveSorted
