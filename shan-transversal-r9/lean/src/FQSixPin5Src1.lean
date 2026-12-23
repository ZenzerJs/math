import FQSixPin5Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 1 514 528),.base (.sameRow 1 514 544),.base (.sameRow 1 514 576),.base (.sameRow 1 514 640),.base (.sameRow 1 514 768),.base (.sameRow 2 19 129),.base (.sameRow 2 28 136),.base (.sameRow 2 37 544)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 2 42 544),.base (.sameRow 2 48 544),.base (.sameRow 2 70 320),.base (.sameRow 2 96 544),.base (.sameRow 2 129 257),.base (.sameRow 2 130 258),.base (.sameRow 2 132 136),.base (.sameRow 2 132 192)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 2 132 384),.base (.sameRow 2 136 144),.base (.sameRow 2 136 264),.base (.sameRow 2 136 384),.base (.sameRow 2 144 192),.base (.sameRow 2 160 544),.base (.sameRow 2 260 264),.base (.sameRow 2 260 272)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 2 264 272),.base (.sameRow 2 288 544),.base (.sameRow 2 516 544),.base (.sameRow 2 520 544),.base (.sameRow 2 528 544),.base (.sameRow 2 544 576),.base (.sameRow 2 544 640),.base (.sameRow 2 544 768)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 3 19 129),.base (.sameRow 3 19 130),.base (.sameRow 3 19 257),.base (.sameRow 3 19 258),.base (.sameRow 3 28 48),.base (.sameRow 3 28 132),.base (.sameRow 3 28 136),.base (.sameRow 3 28 260)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameRow 3 28 264),.base (.sameRow 3 37 48),.base (.sameRow 3 37 129),.base (.sameRow 3 37 160),.base (.sameRow 3 42 48),.base (.sameRow 3 42 130),.base (.sameRow 3 42 264),.base (.sameRow 3 48 160)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameRow 3 70 576),.base (.sameRow 3 73 576),.base (.sameRow 3 80 576),.base (.sameRow 3 96 576),.base (.sameRow 3 129 257),.base (.sameRow 3 130 258),.base (.sameRow 3 132 136),.base (.sameRow 3 132 144)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameRow 3 132 384),.base (.sameRow 3 136 144),.base (.sameRow 3 136 264),.base (.sameRow 3 136 384),.base (.sameRow 3 144 160),.base (.sameRow 3 144 384),.base (.sameRow 3 160 288),.base (.sameRow 3 160 384)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin5
