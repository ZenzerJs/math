import FQPencilPin0Src0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t108 : Array Src := #[.base (.sameRow 0 97 192),.base (.sameRow 0 97 288),.base (.sameRow 0 97 320),.base (.sameRow 0 97 385),.base (.sameRow 0 130 514),.base (.sameRow 0 132 136),.base (.sameRow 0 132 144),.base (.sameRow 0 132 192),.base (.sameRow 0 132 260),.base (.sameRow 0 132 385),.base (.sameRow 0 136 144),.base (.sameRow 0 136 160)]
private theorem ok108 : sourceBatch canon pool i pins db 108 t108=true := by decide +kernel
theorem src120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 120 := sourceExtend h (src108 h) ok108
private def t120 : Array Src := #[.base (.sameRow 0 136 192),.base (.sameRow 0 136 264),.base (.sameRow 0 136 385),.base (.sameRow 0 144 160),.base (.sameRow 0 144 192),.base (.sameRow 0 144 272),.base (.sameRow 0 144 385),.base (.sameRow 0 160 192),.base (.sameRow 0 160 288),.base (.sameRow 0 192 320),.base (.sameRow 0 192 385),.base (.sameRow 0 258 514)]
private theorem ok120 : sourceBatch canon pool i pins db 120 t120=true := by decide +kernel
theorem src132 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 132 := sourceExtend h (src120 h) ok120
private def t132 : Array Src := #[.base (.sameRow 0 260 272),.base (.sameRow 0 260 288),.base (.sameRow 0 260 320),.base (.sameRow 0 260 385),.base (.sameRow 0 264 272),.base (.sameRow 0 264 288),.base (.sameRow 0 264 320),.base (.sameRow 0 272 288),.base (.sameRow 0 272 320),.base (.sameRow 0 272 385),.base (.sameRow 0 288 320),.base (.sameRow 0 288 385)]
private theorem ok132 : sourceBatch canon pool i pins db 132 t132=true := by decide +kernel
theorem src144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 144 := sourceExtend h (src132 h) ok132
private def t144 : Array Src := #[.base (.sameRow 0 320 385),.base (.sameRow 0 514 516),.base (.sameRow 0 514 520),.base (.sameRow 0 514 528),.base (.sameRow 0 514 544),.base (.sameRow 0 514 576),.base (.sameRow 0 514 640),.base (.sameRow 0 514 768),.base (.sameRow 1 7 18),.base (.sameRow 1 7 20),.base (.sameRow 1 7 34),.base (.sameRow 1 7 66)]
private theorem ok144 : sourceBatch canon pool i pins db 144 t144=true := by decide +kernel
theorem src156 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 156 := sourceExtend h (src144 h) ok144
private def t156 : Array Src := #[.base (.sameRow 1 7 68),.base (.sameRow 1 7 97),.base (.sameRow 1 7 260),.base (.sameRow 1 10 520),.base (.sameRow 1 12 520),.base (.sameRow 1 18 20),.base (.sameRow 1 18 34),.base (.sameRow 1 18 48),.base (.sameRow 1 18 66),.base (.sameRow 1 18 80),.base (.sameRow 1 18 130),.base (.sameRow 1 18 144)]
private theorem ok156 : sourceBatch canon pool i pins db 156 t156=true := by decide +kernel
theorem src168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 168 := sourceExtend h (src156 h) ok156
private def t168 : Array Src := #[.base (.sameRow 1 18 258),.base (.sameRow 1 18 272),.base (.sameRow 1 20 36),.base (.sameRow 1 20 48),.base (.sameRow 1 20 68),.base (.sameRow 1 20 80),.base (.sameRow 1 20 132),.base (.sameRow 1 20 144),.base (.sameRow 1 20 260),.base (.sameRow 1 20 272),.base (.sameRow 1 25 520),.base (.sameRow 1 34 36)]
private theorem ok168 : sourceBatch canon pool i pins db 168 t168=true := by decide +kernel
theorem src180 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 180 := sourceExtend h (src168 h) ok168
private def t180 : Array Src := #[.base (.sameRow 1 34 48),.base (.sameRow 1 34 66),.base (.sameRow 1 34 97),.base (.sameRow 1 34 160),.base (.sameRow 1 34 258),.base (.sameRow 1 34 288),.base (.sameRow 1 36 48),.base (.sameRow 1 36 68),.base (.sameRow 1 36 97),.base (.sameRow 1 36 160),.base (.sameRow 1 36 260),.base (.sameRow 1 36 288)]
private theorem ok180 : sourceBatch canon pool i pins db 180 t180=true := by decide +kernel
theorem src192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 192 := sourceExtend h (src180 h) ok180
private def t192 : Array Src := #[.base (.sameRow 1 40 520),.base (.sameRow 1 48 80),.base (.sameRow 1 48 97),.base (.sameRow 1 48 272),.base (.sameRow 1 48 288),.base (.sameRow 1 66 68),.base (.sameRow 1 66 80),.base (.sameRow 1 66 97),.base (.sameRow 1 66 130),.base (.sameRow 1 66 192),.base (.sameRow 1 66 320),.base (.sameRow 1 68 80)]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src204 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 204 := sourceExtend h (src192 h) ok192
end FQPencilPin0
