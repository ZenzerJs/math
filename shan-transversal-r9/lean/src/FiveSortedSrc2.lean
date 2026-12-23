import FiveSortedSrc1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t128 : Array Src := #[.base (.sameRow 0 68 96),.base (.sameRow 0 68 132),.base (.sameRow 0 68 260),.base (.sameRow 0 68 320),.base (.sameRow 0 68 516),.base (.sameRow 0 68 576),.base (.sameRow 0 72 80),.base (.sameRow 0 72 96)]
private theorem ok128 : sourceBatch canon pool i pins db 128 t128=true := by decide +kernel
theorem src136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 136 := sourceExtend h (src128 h) ok128
private def t136 : Array Src := #[.base (.sameRow 0 72 136),.base (.sameRow 0 72 264),.base (.sameRow 0 72 320),.base (.sameRow 0 72 520),.base (.sameRow 0 72 576),.base (.sameRow 0 80 96),.base (.sameRow 0 80 144),.base (.sameRow 0 80 192)]
private theorem ok136 : sourceBatch canon pool i pins db 136 t136=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src136 h) ok136
private def t144 : Array Src := #[.base (.sameRow 0 80 272),.base (.sameRow 0 80 320),.base (.sameRow 0 80 528),.base (.sameRow 0 80 576),.base (.sameRow 0 96 160),.base (.sameRow 0 96 288),.base (.sameRow 0 96 320),.base (.sameRow 0 96 544)]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 152 := sourceExtend h (src144 h) ok144
private def t152 : Array Src := #[.base (.sameRow 0 96 576),.base (.sameRow 0 129 130),.base (.sameRow 0 129 132),.base (.sameRow 0 129 136),.base (.sameRow 0 129 144),.base (.sameRow 0 129 160),.base (.sameRow 0 129 192),.base (.sameRow 0 129 257)]
private theorem ok152 : sourceBatch canon pool i pins db 152 t152=true := by decide +kernel
theorem src160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 160 := sourceExtend h (src152 h) ok152
private def t160 : Array Src := #[.base (.sameRow 0 129 384),.base (.sameRow 0 129 513),.base (.sameRow 0 129 640),.base (.sameRow 0 130 132),.base (.sameRow 0 130 136),.base (.sameRow 0 130 144),.base (.sameRow 0 130 160),.base (.sameRow 0 130 192)]
private theorem ok160 : sourceBatch canon pool i pins db 160 t160=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src160 h) ok160
private def t168 : Array Src := #[.base (.sameRow 0 130 258),.base (.sameRow 0 130 384),.base (.sameRow 0 130 514),.base (.sameRow 0 130 640),.base (.sameRow 0 132 136),.base (.sameRow 0 132 144),.base (.sameRow 0 132 160),.base (.sameRow 0 132 192)]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 176 := sourceExtend h (src168 h) ok168
private def t176 : Array Src := #[.base (.sameRow 0 132 260),.base (.sameRow 0 132 384),.base (.sameRow 0 132 516),.base (.sameRow 0 132 640),.base (.sameRow 0 136 144),.base (.sameRow 0 136 160),.base (.sameRow 0 136 264),.base (.sameRow 0 136 384)]
private theorem ok176 : sourceBatch canon pool i pins db 176 t176=true := by decide +kernel
theorem src184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 184 := sourceExtend h (src176 h) ok176
private def t184 : Array Src := #[.base (.sameRow 0 136 520),.base (.sameRow 0 144 160),.base (.sameRow 0 144 272),.base (.sameRow 0 144 528),.base (.sameRow 0 160 288),.base (.sameRow 0 160 544),.base (.sameRow 0 192 320),.base (.sameRow 0 192 576)]
private theorem ok184 : sourceBatch canon pool i pins db 184 t184=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src184 h) ok184
end FiveSorted
