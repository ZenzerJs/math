import FQSixPin4Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameRow 2 132 384),.base (.sameRow 2 136 384),.base (.sameRow 2 144 528),.base (.sameRow 2 160 384),.base (.sameRow 2 192 320),.base (.sameRow 2 192 384),.base (.sameRow 2 260 264),.base (.sameRow 2 260 288)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameRow 2 260 320),.base (.sameRow 2 260 384),.base (.sameRow 2 264 288),.base (.sameRow 2 264 320),.base (.sameRow 2 264 384),.base (.sameRow 2 272 528),.base (.sameRow 2 288 320),.base (.sameRow 2 288 384)]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.sameRow 2 320 384),.base (.sameRow 2 516 528),.base (.sameRow 2 520 528),.base (.sameRow 2 528 544),.base (.sameRow 2 528 576),.base (.sameRow 2 528 640),.base (.sameRow 2 528 768),.base (.sameRow 3 19 70)]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.sameRow 3 19 257),.base (.sameRow 3 19 258),.base (.sameRow 3 28 48),.base (.sameRow 3 28 260),.base (.sameRow 3 28 264),.base (.sameRow 3 28 272),.base (.sameRow 3 37 48),.base (.sameRow 3 37 70)]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.sameRow 3 37 73),.base (.sameRow 3 37 257),.base (.sameRow 3 37 260),.base (.sameRow 3 42 48),.base (.sameRow 3 42 70),.base (.sameRow 3 42 73),.base (.sameRow 3 42 258),.base (.sameRow 3 42 264)]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.sameRow 3 48 80),.base (.sameRow 3 48 96),.base (.sameRow 3 48 272),.base (.sameRow 3 48 288),.base (.sameRow 3 70 80),.base (.sameRow 3 70 258),.base (.sameRow 3 70 260),.base (.sameRow 3 73 257)]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.sameRow 3 73 264),.base (.sameRow 3 80 272),.base (.sameRow 3 132 640),.base (.sameRow 3 136 640),.base (.sameRow 3 144 640),.base (.sameRow 3 160 640),.base (.sameRow 3 192 640),.base (.sameRow 3 258 260)]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.sameRow 3 258 264),.base (.sameRow 3 258 288),.base (.sameRow 3 260 264),.base (.sameRow 3 260 272),.base (.sameRow 3 260 288),.base (.sameRow 3 264 272),.base (.sameRow 3 272 288),.base (.sameRow 3 384 640)]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FQSixPin4
