import FQSixPin4Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 1 37 132),.base (.sameRow 1 42 514),.base (.sameRow 1 48 80),.base (.sameRow 1 48 96),.base (.sameRow 1 48 144),.base (.sameRow 1 70 514),.base (.sameRow 1 73 129),.base (.sameRow 1 73 136)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 1 80 96),.base (.sameRow 1 80 144),.base (.sameRow 1 96 320),.base (.sameRow 1 129 136),.base (.sameRow 1 130 514),.base (.sameRow 1 132 144),.base (.sameRow 1 132 384),.base (.sameRow 1 136 144)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 1 136 264),.base (.sameRow 1 136 384),.base (.sameRow 1 144 272),.base (.sameRow 1 144 384),.base (.sameRow 1 258 514),.base (.sameRow 1 260 264),.base (.sameRow 1 260 272),.base (.sameRow 1 260 288)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 1 260 384),.base (.sameRow 1 264 272),.base (.sameRow 1 264 288),.base (.sameRow 1 264 320),.base (.sameRow 1 264 384),.base (.sameRow 1 272 288),.base (.sameRow 1 272 384),.base (.sameRow 1 288 320)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 1 288 384),.base (.sameRow 1 320 384),.base (.sameRow 1 514 516),.base (.sameRow 1 514 520),.base (.sameRow 1 514 528),.base (.sameRow 1 514 544),.base (.sameRow 1 514 576),.base (.sameRow 1 514 640)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameRow 1 514 768),.base (.sameRow 2 28 528),.base (.sameRow 2 37 42),.base (.sameRow 2 37 70),.base (.sameRow 2 37 73),.base (.sameRow 2 37 129),.base (.sameRow 2 37 132),.base (.sameRow 2 42 70)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameRow 2 42 73),.base (.sameRow 2 42 130),.base (.sameRow 2 42 136),.base (.sameRow 2 48 528),.base (.sameRow 2 70 130),.base (.sameRow 2 70 132),.base (.sameRow 2 70 320),.base (.sameRow 2 73 96)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameRow 2 73 129),.base (.sameRow 2 73 136),.base (.sameRow 2 73 320),.base (.sameRow 2 80 528),.base (.sameRow 2 96 288),.base (.sameRow 2 130 258),.base (.sameRow 2 132 136),.base (.sameRow 2 132 260)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin4
