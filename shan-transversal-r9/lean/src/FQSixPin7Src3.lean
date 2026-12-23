import FQSixPin7Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.sameRow 2 42 48),.base (.sameRow 2 42 70),.base (.sameRow 2 42 264),.base (.sameRow 2 48 80),.base (.sameRow 2 48 96),.base (.sameRow 2 48 272),.base (.sameRow 2 48 288),.base (.sameRow 2 70 73)]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.sameRow 2 70 80),.base (.sameRow 2 70 320),.base (.sameRow 2 73 80),.base (.sameRow 2 73 257),.base (.sameRow 2 73 264),.base (.sameRow 2 80 96),.base (.sameRow 2 80 272),.base (.sameRow 2 80 320)]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.sameRow 2 96 288),.base (.sameRow 2 96 320),.base (.sameRow 2 132 640),.base (.sameRow 2 136 640),.base (.sameRow 2 144 640),.base (.sameRow 2 160 640),.base (.sameRow 2 192 640),.base (.sameRow 2 260 264)]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.sameRow 2 260 272),.base (.sameRow 2 260 288),.base (.sameRow 2 260 320),.base (.sameRow 2 264 272),.base (.sameRow 2 264 288),.base (.sameRow 2 264 320),.base (.sameRow 2 272 288),.base (.sameRow 2 272 320)]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.sameRow 2 288 320),.base (.sameRow 2 384 640),.base (.sameRow 2 516 640),.base (.sameRow 2 520 640),.base (.sameRow 2 528 640),.base (.sameRow 2 544 640),.base (.sameRow 2 576 640),.base (.sameRow 2 640 768)]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.sameRow 3 19 42),.base (.sameRow 3 19 70),.base (.sameRow 3 19 73),.base (.sameRow 3 19 80),.base (.sameRow 3 19 129),.base (.sameRow 3 28 37),.base (.sameRow 3 28 42),.base (.sameRow 3 28 48)]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.sameRow 3 28 70),.base (.sameRow 3 28 73),.base (.sameRow 3 28 80),.base (.sameRow 3 37 42),.base (.sameRow 3 37 48),.base (.sameRow 3 37 73),.base (.sameRow 3 42 48),.base (.sameRow 3 42 130)]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.sameRow 3 42 136),.base (.sameRow 3 42 160),.base (.sameRow 3 48 80),.base (.sameRow 3 48 96),.base (.sameRow 3 48 144),.base (.sameRow 3 48 160),.base (.sameRow 3 70 80),.base (.sameRow 3 70 96)]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin7
