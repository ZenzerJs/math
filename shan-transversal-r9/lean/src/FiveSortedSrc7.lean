import FiveSortedSrc6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.sameRow 1 272 320),.base (.sameRow 1 272 384),.base (.sameRow 1 272 528),.base (.sameRow 1 272 768),.base (.sameRow 1 288 320),.base (.sameRow 1 288 544),.base (.sameRow 1 288 768),.base (.sameRow 1 320 384)]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.sameRow 1 320 576),.base (.sameRow 1 320 768),.base (.sameRow 1 384 768),.base (.sameRow 1 513 514),.base (.sameRow 1 513 516),.base (.sameRow 1 513 520),.base (.sameRow 1 513 528),.base (.sameRow 1 513 544)]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.sameRow 1 513 576),.base (.sameRow 1 513 768),.base (.sameRow 1 514 516),.base (.sameRow 1 514 520),.base (.sameRow 1 514 528),.base (.sameRow 1 514 544),.base (.sameRow 1 514 576),.base (.sameRow 1 514 768)]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.sameRow 1 516 520),.base (.sameRow 1 516 528),.base (.sameRow 1 516 544),.base (.sameRow 1 516 576),.base (.sameRow 1 516 768),.base (.sameRow 1 520 528),.base (.sameRow 1 520 544),.base (.sameRow 1 520 576)]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.sameRow 1 520 768),.base (.sameRow 1 528 544),.base (.sameRow 1 528 576),.base (.sameRow 1 528 768),.base (.sameRow 1 544 576),.base (.sameRow 1 544 640),.base (.sameRow 1 544 768),.base (.sameRow 1 576 640)]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.sameRow 1 576 768),.base (.sameRow 1 640 768),.base (.sameRow 2 13 22),.base (.sameRow 2 13 24),.base (.sameRow 2 13 36),.base (.sameRow 2 13 42),.base (.sameRow 2 13 49),.base (.sameRow 2 13 67)]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 496 := sourceExtend h (src488 h) ok488
private def t496 : Array Src := #[.base (.sameRow 2 13 68),.base (.sameRow 2 13 72),.base (.sameRow 2 13 132),.base (.sameRow 2 13 136),.base (.sameRow 2 13 257),.base (.sameRow 2 13 260),.base (.sameRow 2 13 264),.base (.sameRow 2 13 513)]
private theorem ok496 : sourceBatch canon pool i pins db 496 t496=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src496 h) ok496
private def t504 : Array Src := #[.base (.sameRow 2 13 516),.base (.sameRow 2 13 520),.base (.sameRow 2 22 24),.base (.sameRow 2 22 36),.base (.sameRow 2 22 42),.base (.sameRow 2 22 49),.base (.sameRow 2 22 67),.base (.sameRow 2 22 68)]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 512 := sourceExtend h (src504 h) ok504
end FiveSorted
