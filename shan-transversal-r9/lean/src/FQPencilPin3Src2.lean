import FQPencilPin3Src1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t204 : Array Src := #[.base (.sameRow 1 48 160),.base (.sameRow 1 48 272),.base (.sameRow 1 48 288),.base (.sameRow 1 66 514),.base (.sameRow 1 68 72),.base (.sameRow 1 68 80),.base (.sameRow 1 68 132),.base (.sameRow 1 68 192),.base (.sameRow 1 68 260),.base (.sameRow 1 68 320),.base (.sameRow 1 72 80),.base (.sameRow 1 72 97)]
private theorem ok204 : sourceBatch canon pool i pins db 204 t204=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src204 h) ok204
private def t216 : Array Src := #[.base (.sameRow 1 72 136),.base (.sameRow 1 72 192),.base (.sameRow 1 72 264),.base (.sameRow 1 72 320),.base (.sameRow 1 80 97),.base (.sameRow 1 80 144),.base (.sameRow 1 80 192),.base (.sameRow 1 80 272),.base (.sameRow 1 80 320),.base (.sameRow 1 97 160),.base (.sameRow 1 97 192),.base (.sameRow 1 97 288)]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src228 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 228 := sourceExtend h (src216 h) ok216
private def t228 : Array Src := #[.base (.sameRow 1 97 320),.base (.sameRow 1 97 385),.base (.sameRow 1 130 514),.base (.sameRow 1 132 144),.base (.sameRow 1 132 160),.base (.sameRow 1 132 192),.base (.sameRow 1 132 260),.base (.sameRow 1 132 385),.base (.sameRow 1 136 144),.base (.sameRow 1 136 160),.base (.sameRow 1 136 192),.base (.sameRow 1 136 264)]
private theorem ok228 : sourceBatch canon pool i pins db 228 t228=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src228 h) ok228
private def t240 : Array Src := #[.base (.sameRow 1 144 160),.base (.sameRow 1 144 192),.base (.sameRow 1 144 272),.base (.sameRow 1 144 385),.base (.sameRow 1 160 192),.base (.sameRow 1 160 288),.base (.sameRow 1 160 385),.base (.sameRow 1 192 320),.base (.sameRow 1 192 385),.base (.sameRow 1 258 514),.base (.sameRow 1 260 264),.base (.sameRow 1 260 272)]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src252 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 252 := sourceExtend h (src240 h) ok240
private def t252 : Array Src := #[.base (.sameRow 1 260 288),.base (.sameRow 1 260 320),.base (.sameRow 1 260 385),.base (.sameRow 1 264 272),.base (.sameRow 1 264 288),.base (.sameRow 1 264 320),.base (.sameRow 1 272 288),.base (.sameRow 1 272 320),.base (.sameRow 1 272 385),.base (.sameRow 1 288 320),.base (.sameRow 1 288 385),.base (.sameRow 1 320 385)]
private theorem ok252 : sourceBatch canon pool i pins db 252 t252=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src252 h) ok252
private def t264 : Array Src := #[.base (.sameRow 1 514 516),.base (.sameRow 1 514 520),.base (.sameRow 1 514 528),.base (.sameRow 1 514 544),.base (.sameRow 1 514 576),.base (.sameRow 1 514 640),.base (.sameRow 1 514 768),.base (.sameRow 2 7 18),.base (.sameRow 2 7 20),.base (.sameRow 2 7 34),.base (.sameRow 2 7 66),.base (.sameRow 2 7 97)]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src276 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 276 := sourceExtend h (src264 h) ok264
private def t276 : Array Src := #[.base (.sameRow 2 7 130),.base (.sameRow 2 7 132),.base (.sameRow 2 7 258),.base (.sameRow 2 7 260),.base (.sameRow 2 7 385),.base (.sameRow 2 10 520),.base (.sameRow 2 12 520),.base (.sameRow 2 18 20),.base (.sameRow 2 18 34),.base (.sameRow 2 18 48),.base (.sameRow 2 18 66),.base (.sameRow 2 18 80)]
private theorem ok276 : sourceBatch canon pool i pins db 276 t276=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src276 h) ok276
private def t288 : Array Src := #[.base (.sameRow 2 18 130),.base (.sameRow 2 18 144),.base (.sameRow 2 18 258),.base (.sameRow 2 18 272),.base (.sameRow 2 20 36),.base (.sameRow 2 20 48),.base (.sameRow 2 20 68),.base (.sameRow 2 20 80),.base (.sameRow 2 20 132),.base (.sameRow 2 20 144),.base (.sameRow 2 20 260),.base (.sameRow 2 20 272)]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src300 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 300 := sourceExtend h (src288 h) ok288
end FQPencilPin3
