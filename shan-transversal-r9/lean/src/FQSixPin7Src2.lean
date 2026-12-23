import FQSixPin7Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameRow 1 96 288),.base (.sameRow 1 96 320),.base (.sameRow 1 129 160),.base (.sameRow 1 129 192),.base (.sameRow 1 129 384),.base (.sameRow 1 130 514),.base (.sameRow 1 132 136),.base (.sameRow 1 132 144)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameRow 1 132 160),.base (.sameRow 1 132 192),.base (.sameRow 1 132 260),.base (.sameRow 1 132 384),.base (.sameRow 1 136 144),.base (.sameRow 1 136 160),.base (.sameRow 1 136 192),.base (.sameRow 1 136 264)]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.sameRow 1 136 384),.base (.sameRow 1 144 160),.base (.sameRow 1 144 192),.base (.sameRow 1 144 272),.base (.sameRow 1 144 384),.base (.sameRow 1 160 192),.base (.sameRow 1 160 288),.base (.sameRow 1 160 384)]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.sameRow 1 192 320),.base (.sameRow 1 192 384),.base (.sameRow 1 258 514),.base (.sameRow 1 260 264),.base (.sameRow 1 260 272),.base (.sameRow 1 260 288),.base (.sameRow 1 260 320),.base (.sameRow 1 260 384)]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.sameRow 1 264 272),.base (.sameRow 1 264 288),.base (.sameRow 1 264 320),.base (.sameRow 1 264 384),.base (.sameRow 1 272 288),.base (.sameRow 1 272 320),.base (.sameRow 1 272 384),.base (.sameRow 1 288 320)]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.sameRow 1 288 384),.base (.sameRow 1 320 384),.base (.sameRow 1 514 516),.base (.sameRow 1 514 520),.base (.sameRow 1 514 528),.base (.sameRow 1 514 544),.base (.sameRow 1 514 576),.base (.sameRow 1 514 640)]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.sameRow 1 514 768),.base (.sameRow 2 19 37),.base (.sameRow 2 19 42),.base (.sameRow 2 19 48),.base (.sameRow 2 19 70),.base (.sameRow 2 19 73),.base (.sameRow 2 19 80),.base (.sameRow 2 19 257)]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.sameRow 2 19 258),.base (.sameRow 2 19 272),.base (.sameRow 2 28 42),.base (.sameRow 2 28 48),.base (.sameRow 2 28 73),.base (.sameRow 2 37 48),.base (.sameRow 2 37 70),.base (.sameRow 2 37 257)]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin7
