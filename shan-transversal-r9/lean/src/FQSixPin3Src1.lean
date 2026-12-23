import FQSixPin3Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 2 129 257),.base (.sameRow 2 130 258),.base (.sameRow 2 132 260),.base (.sameRow 2 132 384),.base (.sameRow 2 136 264),.base (.sameRow 2 144 528),.base (.sameRow 2 260 384),.base (.sameRow 2 272 528)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 2 516 528),.base (.sameRow 2 520 528),.base (.sameRow 2 528 576),.base (.sameRow 2 528 640),.base (.sameRow 2 528 768),.base (.sameRow 3 28 80),.base (.sameRow 3 37 544),.base (.sameRow 3 42 544)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 3 48 544),.base (.sameRow 3 70 80),.base (.sameRow 3 96 544),.base (.sameRow 3 132 384),.base (.sameRow 3 136 264),.base (.sameRow 3 144 272),.base (.sameRow 3 144 384),.base (.sameRow 3 160 544)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 3 192 384),.base (.sameRow 3 260 384),.base (.sameRow 3 272 384),.base (.sameRow 3 288 544),.base (.sameRow 3 320 384),.base (.sameRow 3 516 544),.base (.sameRow 3 520 544),.base (.sameRow 3 544 576)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 3 544 640),.base (.sameRow 3 544 768),.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 96),.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 264),.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 320)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameBlock 0 1 384),.base (.sameBlock 0 2 96),.base (.sameBlock 0 2 136),.base (.sameBlock 0 2 260),.base (.sameBlock 0 2 264),.base (.sameBlock 0 2 288),.base (.sameBlock 0 2 384),.base (.sameBlock 0 3 80)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameBlock 0 3 132),.base (.sameBlock 0 3 192),.base (.sameBlock 0 3 258),.base (.sameBlock 0 3 260),.base (.sameBlock 0 3 264),.base (.sameBlock 0 3 320),.base (.sameBlock 0 3 384),.base (.sameBlock 1 2 129)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameBlock 1 2 132),.base (.sameBlock 1 2 260),.base (.sameBlock 1 2 264),.base (.sameBlock 1 2 384),.base (.twoTriples 1 2 37 73),.base (.twoTriples 1 2 73 37),.base (.sameBlock 1 3 129),.base (.sameBlock 1 3 132)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin3
