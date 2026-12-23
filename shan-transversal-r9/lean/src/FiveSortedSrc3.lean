import FiveSortedSrc2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.sameRow 0 257 258),.base (.sameRow 0 257 260),.base (.sameRow 0 257 264),.base (.sameRow 0 257 272),.base (.sameRow 0 257 288),.base (.sameRow 0 257 320),.base (.sameRow 0 257 513),.base (.sameRow 0 257 768)]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.sameRow 0 258 260),.base (.sameRow 0 258 264),.base (.sameRow 0 258 272),.base (.sameRow 0 258 288),.base (.sameRow 0 258 320),.base (.sameRow 0 258 514),.base (.sameRow 0 258 768),.base (.sameRow 0 260 264)]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.sameRow 0 260 272),.base (.sameRow 0 260 288),.base (.sameRow 0 260 320),.base (.sameRow 0 260 516),.base (.sameRow 0 260 768),.base (.sameRow 0 264 272),.base (.sameRow 0 264 288),.base (.sameRow 0 264 320)]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.sameRow 0 264 520),.base (.sameRow 0 264 768),.base (.sameRow 0 272 288),.base (.sameRow 0 272 320),.base (.sameRow 0 272 384),.base (.sameRow 0 272 528),.base (.sameRow 0 272 768),.base (.sameRow 0 288 320)]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.sameRow 0 288 544),.base (.sameRow 0 288 768),.base (.sameRow 0 320 384),.base (.sameRow 0 320 576),.base (.sameRow 0 320 768),.base (.sameRow 0 384 768),.base (.sameRow 0 513 514),.base (.sameRow 0 513 516)]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.sameRow 0 513 520),.base (.sameRow 0 513 528),.base (.sameRow 0 513 544),.base (.sameRow 0 513 576),.base (.sameRow 0 513 768),.base (.sameRow 0 514 516),.base (.sameRow 0 514 520),.base (.sameRow 0 514 528)]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.sameRow 0 514 544),.base (.sameRow 0 514 576),.base (.sameRow 0 514 768),.base (.sameRow 0 516 520),.base (.sameRow 0 516 528),.base (.sameRow 0 516 544),.base (.sameRow 0 516 576),.base (.sameRow 0 516 768)]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.sameRow 0 520 528),.base (.sameRow 0 520 544),.base (.sameRow 0 520 576),.base (.sameRow 0 520 640),.base (.sameRow 0 520 768),.base (.sameRow 0 528 544),.base (.sameRow 0 528 576),.base (.sameRow 0 528 768)]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FiveSorted
