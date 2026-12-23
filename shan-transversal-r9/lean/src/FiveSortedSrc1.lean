import FiveSortedSrc0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 0 22 260),.base (.sameRow 0 22 272),.base (.sameRow 0 22 514),.base (.sameRow 0 22 516),.base (.sameRow 0 22 528),.base (.sameRow 0 24 42),.base (.sameRow 0 24 49),.base (.sameRow 0 24 72)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 0 24 80),.base (.sameRow 0 24 136),.base (.sameRow 0 24 144),.base (.sameRow 0 24 264),.base (.sameRow 0 24 272),.base (.sameRow 0 24 520),.base (.sameRow 0 24 528),.base (.sameRow 0 36 42)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 0 36 49),.base (.sameRow 0 36 68),.base (.sameRow 0 36 96),.base (.sameRow 0 36 132),.base (.sameRow 0 36 160),.base (.sameRow 0 36 260),.base (.sameRow 0 36 288),.base (.sameRow 0 36 516)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 0 36 544),.base (.sameRow 0 42 49),.base (.sameRow 0 42 67),.base (.sameRow 0 42 72),.base (.sameRow 0 42 96),.base (.sameRow 0 42 130),.base (.sameRow 0 42 136),.base (.sameRow 0 42 160)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 0 42 258),.base (.sameRow 0 42 264),.base (.sameRow 0 42 288),.base (.sameRow 0 42 514),.base (.sameRow 0 42 520),.base (.sameRow 0 42 544),.base (.sameRow 0 49 67),.base (.sameRow 0 49 80)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameRow 0 49 96),.base (.sameRow 0 49 129),.base (.sameRow 0 49 144),.base (.sameRow 0 49 160),.base (.sameRow 0 49 257),.base (.sameRow 0 49 272),.base (.sameRow 0 49 288),.base (.sameRow 0 49 513)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameRow 0 49 528),.base (.sameRow 0 49 544),.base (.sameRow 0 67 68),.base (.sameRow 0 67 72),.base (.sameRow 0 67 80),.base (.sameRow 0 67 96),.base (.sameRow 0 67 129),.base (.sameRow 0 67 130)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameRow 0 67 257),.base (.sameRow 0 67 258),.base (.sameRow 0 67 320),.base (.sameRow 0 67 513),.base (.sameRow 0 67 514),.base (.sameRow 0 67 576),.base (.sameRow 0 68 72),.base (.sameRow 0 68 80)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FiveSorted
