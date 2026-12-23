import FQSixPin11Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin11
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameRow 3 513 640),.base (.sameRow 3 514 640),.base (.sameRow 3 516 640),.base (.sameRow 3 520 640),.base (.sameRow 3 640 768),.base (.sameBlock 0 1 129),.base (.sameBlock 0 1 130),.base (.sameBlock 0 1 132)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameBlock 0 1 136),.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 320),.base (.sameBlock 0 1 384),.base (.twoTriples 0 1 37 19),.base (.twoTriples 0 1 37 28),.base (.twoTriples 0 1 37 70),.base (.twoTriples 0 1 37 73)]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.twoTriples 0 1 42 19),.base (.twoTriples 0 1 42 28),.base (.twoTriples 0 1 42 73),.base (.twoTriples 0 1 70 19),.base (.twoTriples 0 1 70 73),.base (.twoTriples 0 1 73 19),.base (.twoTriples 0 1 73 28),.base (.twoTriples 0 1 73 70)]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.sameBlock 0 2 129),.base (.sameBlock 0 2 130),.base (.sameBlock 0 2 132),.base (.sameBlock 0 2 136),.base (.sameBlock 0 2 160),.base (.sameBlock 0 2 288),.base (.sameBlock 0 2 384),.base (.twoTriples 0 2 73 19)]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.twoTriples 0 2 73 28),.base (.twoTriples 0 2 73 37),.base (.twoTriples 0 2 73 42),.base (.sameBlock 0 3 288),.base (.twoTriples 0 3 37 19),.base (.twoTriples 0 3 37 28),.base (.twoTriples 0 3 37 42),.base (.twoTriples 0 3 42 28)]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.twoTriples 0 3 70 42),.base (.twoTriples 0 3 73 19),.base (.twoTriples 0 3 73 28),.base (.twoTriples 0 3 73 37),.base (.twoTriples 0 3 73 42),.base (.twoTriples 0 3 73 70),.base (.sameBlock 1 2 129),.base (.sameBlock 1 2 130)]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.sameBlock 1 2 132),.base (.sameBlock 1 2 136),.base (.sameBlock 1 2 144),.base (.sameBlock 1 2 384),.base (.twoTriples 1 2 19 28),.base (.sameBlock 1 3 272),.base (.twoTriples 1 3 19 28),.base (.twoTriples 1 3 19 37)]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.twoTriples 1 3 19 42),.base (.twoTriples 1 3 28 19),.base (.twoTriples 1 3 28 42),.base (.twoTriples 1 3 70 19),.base (.twoTriples 1 3 70 37),.base (.twoTriples 1 3 70 42),.base (.twoTriples 1 3 73 28),.base (.sameBlock 2 3 272)]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin11
