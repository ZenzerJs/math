import FQSixPin1Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t64 : Array Src := #[.base (.sameRow 2 257 288),.base (.sameRow 2 258 288),.base (.sameRow 2 260 516),.base (.sameRow 2 264 288),.base (.sameRow 2 516 520),.base (.sameRow 2 516 528),.base (.sameRow 2 516 544),.base (.sameRow 2 516 576)]
private theorem ok64 : sourceBatch canon pool i pins db 64 t64=true := by decide +kernel
theorem src72 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 72 := sourceExtend h (src64 h) ok64
private def t72 : Array Src := #[.base (.sameRow 2 516 640),.base (.sameRow 2 516 768),.base (.sameRow 3 28 528),.base (.sameRow 3 37 70),.base (.sameRow 3 37 260),.base (.sameRow 3 42 70),.base (.sameRow 3 42 96),.base (.sameRow 3 42 130)]
private theorem ok72 : sourceBatch canon pool i pins db 72 t72=true := by decide +kernel
theorem src80 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 80 := sourceExtend h (src72 h) ok72
private def t80 : Array Src := #[.base (.sameRow 3 48 528),.base (.sameRow 3 73 96),.base (.sameRow 3 80 528),.base (.sameRow 3 129 257),.base (.sameRow 3 136 384),.base (.sameRow 3 144 528),.base (.sameRow 3 160 384),.base (.sameRow 3 192 384)]
private theorem ok80 : sourceBatch canon pool i pins db 80 t80=true := by decide +kernel
theorem src88 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 88 := sourceExtend h (src80 h) ok80
private def t88 : Array Src := #[.base (.sameRow 3 264 384),.base (.sameRow 3 272 528),.base (.sameRow 3 288 320),.base (.sameRow 3 288 384),.base (.sameRow 3 320 384),.base (.sameRow 3 520 528),.base (.sameRow 3 528 544),.base (.sameRow 3 528 576)]
private theorem ok88 : sourceBatch canon pool i pins db 88 t88=true := by decide +kernel
theorem src96 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 96 := sourceExtend h (src88 h) ok88
private def t96 : Array Src := #[.base (.sameRow 3 528 640),.base (.sameRow 3 528 768),.base (.sameBlock 0 1 96),.base (.sameBlock 0 1 132),.base (.sameBlock 0 1 136),.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 384),.base (.sameBlock 0 2 258)]
private theorem ok96 : sourceBatch canon pool i pins db 96 t96=true := by decide +kernel
theorem src104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 104 := sourceExtend h (src96 h) ok96
private def t104 : Array Src := #[.base (.sameBlock 0 2 264),.base (.sameBlock 0 2 272),.base (.sameBlock 0 2 384),.base (.sameBlock 0 3 96),.base (.sameBlock 0 3 130),.base (.sameBlock 0 3 132),.base (.sameBlock 0 3 136),.base (.sameBlock 0 3 160)]
private theorem ok104 : sourceBatch canon pool i pins db 104 t104=true := by decide +kernel
theorem src112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 112 := sourceExtend h (src104 h) ok104
private def t112 : Array Src := #[.base (.sameBlock 0 3 192),.base (.sameBlock 0 3 320),.base (.sameBlock 0 3 384),.base (.sameBlock 1 2 129),.base (.sameBlock 1 2 257),.base (.sameBlock 1 2 264),.base (.sameBlock 1 2 384),.base (.sameBlock 1 3 96)]
private theorem ok112 : sourceBatch canon pool i pins db 112 t112=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src112 h) ok112
private def t120 : Array Src := #[.base (.sameBlock 1 3 129),.base (.sameBlock 1 3 132),.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 160),.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 288),.base (.sameBlock 1 3 384),.base (.twoTriples 1 3 37 70)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 128 := sourceExtend h (src120 h) ok120
end FQSixPin1
