import FiveSortedSrc9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t640 : Array Src := #[.base (.sameRow 2 160 384),.base (.sameRow 2 160 544),.base (.sameRow 2 160 640),.base (.sameRow 2 192 320),.base (.sameRow 2 192 384),.base (.sameRow 2 192 576),.base (.sameRow 2 192 640),.base (.sameRow 2 257 258)]
private theorem ok640 : sourceBatch canon pool i pins db 640 t640=true := by decide +kernel
theorem src648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 648 := sourceExtend h (src640 h) ok640
private def t648 : Array Src := #[.base (.sameRow 2 257 260),.base (.sameRow 2 257 264),.base (.sameRow 2 257 272),.base (.sameRow 2 257 288),.base (.sameRow 2 257 320),.base (.sameRow 2 257 384),.base (.sameRow 2 257 513),.base (.sameRow 2 257 768)]
private theorem ok648 : sourceBatch canon pool i pins db 648 t648=true := by decide +kernel
theorem src656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 656 := sourceExtend h (src648 h) ok648
private def t656 : Array Src := #[.base (.sameRow 2 258 260),.base (.sameRow 2 258 264),.base (.sameRow 2 258 272),.base (.sameRow 2 258 288),.base (.sameRow 2 258 320),.base (.sameRow 2 258 384),.base (.sameRow 2 258 514),.base (.sameRow 2 258 768)]
private theorem ok656 : sourceBatch canon pool i pins db 656 t656=true := by decide +kernel
theorem src664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 664 := sourceExtend h (src656 h) ok656
private def t664 : Array Src := #[.base (.sameRow 2 260 264),.base (.sameRow 2 260 272),.base (.sameRow 2 260 288),.base (.sameRow 2 260 320),.base (.sameRow 2 260 384),.base (.sameRow 2 260 516),.base (.sameRow 2 260 768),.base (.sameRow 2 264 272)]
private theorem ok664 : sourceBatch canon pool i pins db 664 t664=true := by decide +kernel
theorem src672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 672 := sourceExtend h (src664 h) ok664
private def t672 : Array Src := #[.base (.sameRow 2 264 288),.base (.sameRow 2 264 320),.base (.sameRow 2 264 384),.base (.sameRow 2 264 520),.base (.sameRow 2 264 768),.base (.sameRow 2 272 288),.base (.sameRow 2 272 320),.base (.sameRow 2 272 384)]
private theorem ok672 : sourceBatch canon pool i pins db 672 t672=true := by decide +kernel
theorem src680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 680 := sourceExtend h (src672 h) ok672
private def t680 : Array Src := #[.base (.sameRow 2 272 528),.base (.sameRow 2 272 768),.base (.sameRow 2 288 320),.base (.sameRow 2 288 384),.base (.sameRow 2 288 544),.base (.sameRow 2 288 768),.base (.sameRow 2 320 384),.base (.sameRow 2 320 576)]
private theorem ok680 : sourceBatch canon pool i pins db 680 t680=true := by decide +kernel
theorem src688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 688 := sourceExtend h (src680 h) ok680
private def t688 : Array Src := #[.base (.sameRow 2 320 768),.base (.sameRow 2 384 640),.base (.sameRow 2 384 768),.base (.sameRow 2 513 514),.base (.sameRow 2 513 516),.base (.sameRow 2 513 520),.base (.sameRow 2 513 528),.base (.sameRow 2 513 544)]
private theorem ok688 : sourceBatch canon pool i pins db 688 t688=true := by decide +kernel
theorem src696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 696 := sourceExtend h (src688 h) ok688
private def t696 : Array Src := #[.base (.sameRow 2 513 576),.base (.sameRow 2 513 768),.base (.sameRow 2 514 516),.base (.sameRow 2 514 520),.base (.sameRow 2 514 528),.base (.sameRow 2 514 544),.base (.sameRow 2 514 576),.base (.sameRow 2 514 768)]
private theorem ok696 : sourceBatch canon pool i pins db 696 t696=true := by decide +kernel
theorem src704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 704 := sourceExtend h (src696 h) ok696
end FiveSorted
