import FQSixPin5Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameRow 3 192 576),.base (.sameRow 3 260 264),.base (.sameRow 3 260 272),.base (.sameRow 3 260 384),.base (.sameRow 3 264 272),.base (.sameRow 3 264 288),.base (.sameRow 3 264 384),.base (.sameRow 3 272 384)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameRow 3 288 384),.base (.sameRow 3 320 576),.base (.sameRow 3 516 576),.base (.sameRow 3 520 576),.base (.sameRow 3 528 576),.base (.sameRow 3 576 640),.base (.sameRow 3 576 768),.base (.sameBlock 0 1 144)]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.sameBlock 0 1 260),.base (.sameBlock 0 1 264),.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 320),.base (.sameBlock 0 1 384),.base (.sameBlock 0 2 130),.base (.sameBlock 0 2 132),.base (.sameBlock 0 2 136)]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.sameBlock 0 2 192),.base (.sameBlock 0 2 384),.base (.twoTriples 0 2 42 19),.base (.sameBlock 0 3 130),.base (.sameBlock 0 3 132),.base (.sameBlock 0 3 136),.base (.sameBlock 0 3 160),.base (.sameBlock 0 3 264)]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.sameBlock 0 3 384),.base (.twoTriples 0 3 28 19),.base (.twoTriples 0 3 42 19),.base (.sameBlock 1 2 129),.base (.sameBlock 1 2 132),.base (.sameBlock 1 2 136),.base (.sameBlock 1 2 384),.base (.twoTriples 1 2 37 19)]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.sameBlock 1 3 129),.base (.sameBlock 1 3 132),.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 260),.base (.sameBlock 1 3 264),.base (.sameBlock 1 3 384),.base (.twoTriples 1 3 28 19),.base (.twoTriples 1 3 37 19)]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.sameBlock 2 3 19),.base (.sameBlock 2 3 129),.base (.sameBlock 2 3 130),.base (.sameBlock 2 3 132),.base (.sameBlock 2 3 144),.base (.sameBlock 2 3 257),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 384)]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.sameBlock 2 3 544),.base (.forbidden [(0,132),(2,544),(3,19)]),.base (.forbidden [(1,132),(2,544),(3,19)]),.base (.forbidden [(0,132),(2,19),(3,576)]),.base (.forbidden [(1,132),(2,19),(3,576)]),.base (.forbidden [(0,136),(2,544),(3,19)]),.base (.forbidden [(1,136),(2,544),(3,19)]),.base (.forbidden [(0,136),(2,19),(3,576)])]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin5
