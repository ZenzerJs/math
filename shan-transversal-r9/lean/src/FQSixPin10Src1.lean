import FQSixPin10Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 1 37 70),.base (.sameRow 1 37 73),.base (.sameRow 1 37 96),.base (.sameRow 1 37 129),.base (.sameRow 1 37 132),.base (.sameRow 1 37 160),.base (.sameRow 1 37 257),.base (.sameRow 1 37 260)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 1 37 288),.base (.sameRow 1 42 70),.base (.sameRow 1 42 96),.base (.sameRow 1 42 130),.base (.sameRow 1 42 136),.base (.sameRow 1 42 160),.base (.sameRow 1 42 258),.base (.sameRow 1 42 264)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 1 42 288),.base (.sameRow 1 48 528),.base (.sameRow 1 70 73),.base (.sameRow 1 70 96),.base (.sameRow 1 70 130),.base (.sameRow 1 70 258),.base (.sameRow 1 70 260),.base (.sameRow 1 70 320)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 1 73 96),.base (.sameRow 1 73 129),.base (.sameRow 1 73 136),.base (.sameRow 1 73 257),.base (.sameRow 1 73 264),.base (.sameRow 1 73 320),.base (.sameRow 1 80 528),.base (.sameRow 1 96 192)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 1 129 257),.base (.sameRow 1 130 132),.base (.sameRow 1 130 136),.base (.sameRow 1 130 160),.base (.sameRow 1 130 258),.base (.sameRow 1 130 384),.base (.sameRow 1 132 160),.base (.sameRow 1 132 192)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameRow 1 136 160),.base (.sameRow 1 136 264),.base (.sameRow 1 136 384),.base (.sameRow 1 144 528),.base (.sameRow 1 160 192),.base (.sameRow 1 160 288),.base (.sameRow 1 160 384),.base (.sameRow 1 192 320)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameRow 1 258 260),.base (.sameRow 1 258 264),.base (.sameRow 1 258 288),.base (.sameRow 1 258 320),.base (.sameRow 1 258 384),.base (.sameRow 1 260 264),.base (.sameRow 1 260 288),.base (.sameRow 1 260 320)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameRow 1 264 320),.base (.sameRow 1 264 384),.base (.sameRow 1 272 528),.base (.sameRow 1 288 320),.base (.sameRow 1 288 384),.base (.sameRow 1 514 528),.base (.sameRow 1 516 528),.base (.sameRow 1 520 528)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin10
