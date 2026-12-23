import FQSixPin11Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin11
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 1 257 384),.base (.sameRow 1 258 260),.base (.sameRow 1 258 264),.base (.sameRow 1 258 384),.base (.sameRow 1 260 264),.base (.sameRow 1 260 384),.base (.sameRow 1 264 384),.base (.sameRow 1 288 544)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 1 513 544),.base (.sameRow 1 514 544),.base (.sameRow 1 516 544),.base (.sameRow 1 520 544),.base (.sameRow 1 544 640),.base (.sameRow 1 544 768),.base (.sameRow 2 19 144),.base (.sameRow 2 28 144)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 2 37 160),.base (.sameRow 2 42 160),.base (.sameRow 2 70 576),.base (.sameRow 2 73 576),.base (.sameRow 2 129 160),.base (.sameRow 2 129 384),.base (.sameRow 2 132 160),.base (.sameRow 2 136 160)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 2 136 384),.base (.sameRow 2 144 272),.base (.sameRow 2 160 288),.base (.sameRow 2 192 576),.base (.sameRow 2 257 258),.base (.sameRow 2 257 264),.base (.sameRow 2 257 384),.base (.sameRow 2 258 260)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 2 258 384),.base (.sameRow 2 260 264),.base (.sameRow 2 260 384),.base (.sameRow 2 264 384),.base (.sameRow 2 320 576),.base (.sameRow 2 513 576),.base (.sameRow 2 514 576),.base (.sameRow 2 516 576)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameRow 2 520 576),.base (.sameRow 2 576 640),.base (.sameRow 2 576 768),.base (.sameRow 3 19 28),.base (.sameRow 3 19 37),.base (.sameRow 3 19 272),.base (.sameRow 3 28 42),.base (.sameRow 3 28 272)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameRow 3 37 42),.base (.sameRow 3 37 288),.base (.sameRow 3 42 70),.base (.sameRow 3 42 73),.base (.sameRow 3 70 320),.base (.sameRow 3 73 320),.base (.sameRow 3 129 640),.base (.sameRow 3 130 640)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameRow 3 132 640),.base (.sameRow 3 136 640),.base (.sameRow 3 257 260),.base (.sameRow 3 257 320),.base (.sameRow 3 258 320),.base (.sameRow 3 260 320),.base (.sameRow 3 264 320),.base (.sameRow 3 384 640)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin11
