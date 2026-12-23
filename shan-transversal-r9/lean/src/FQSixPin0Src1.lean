import FQSixPin0Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 2 37 516),.base (.sameRow 2 42 258),.base (.sameRow 2 42 264),.base (.sameRow 2 48 288),.base (.sameRow 2 70 516),.base (.sameRow 2 73 257),.base (.sameRow 2 80 144),.base (.sameRow 2 96 288)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 2 129 257),.base (.sameRow 2 130 258),.base (.sameRow 2 132 516),.base (.sameRow 2 136 264),.base (.sameRow 2 144 160),.base (.sameRow 2 144 192),.base (.sameRow 2 160 192),.base (.sameRow 2 260 516)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 2 288 320),.base (.sameRow 2 516 528),.base (.sameRow 2 516 544),.base (.sameRow 2 516 576),.base (.sameRow 2 516 640),.base (.sameRow 2 516 768),.base (.sameRow 3 19 129),.base (.sameRow 3 19 130)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 3 19 257),.base (.sameRow 3 28 520),.base (.sameRow 3 37 129),.base (.sameRow 3 37 257),.base (.sameRow 3 37 260),.base (.sameRow 3 42 520),.base (.sameRow 3 48 96),.base (.sameRow 3 48 160)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 3 48 288),.base (.sameRow 3 70 258),.base (.sameRow 3 70 260),.base (.sameRow 3 73 520),.base (.sameRow 3 80 96),.base (.sameRow 3 80 144),.base (.sameRow 3 80 192),.base (.sameRow 3 80 320)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameRow 3 96 160),.base (.sameRow 3 96 192),.base (.sameRow 3 96 288),.base (.sameRow 3 96 320),.base (.sameRow 3 129 257),.base (.sameRow 3 130 258),.base (.sameRow 3 132 260),.base (.sameRow 3 136 520)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameRow 3 144 160),.base (.sameRow 3 144 192),.base (.sameRow 3 144 384),.base (.sameRow 3 160 192),.base (.sameRow 3 160 384),.base (.sameRow 3 192 320),.base (.sameRow 3 192 384),.base (.sameRow 3 260 272)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameRow 3 260 288),.base (.sameRow 3 260 320),.base (.sameRow 3 264 520),.base (.sameRow 3 272 384),.base (.sameRow 3 288 320),.base (.sameRow 3 288 384),.base (.sameRow 3 320 384),.base (.sameRow 3 520 528)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin0
