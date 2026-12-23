import FiveSortedSrc8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t576 : Array Src := #[.base (.sameRow 2 67 576),.base (.sameRow 2 68 72),.base (.sameRow 2 68 80),.base (.sameRow 2 68 96),.base (.sameRow 2 68 132),.base (.sameRow 2 68 192),.base (.sameRow 2 68 260),.base (.sameRow 2 68 320)]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 584 := sourceExtend h (src576 h) ok576
private def t584 : Array Src := #[.base (.sameRow 2 68 516),.base (.sameRow 2 68 576),.base (.sameRow 2 72 80),.base (.sameRow 2 72 96),.base (.sameRow 2 72 136),.base (.sameRow 2 72 192),.base (.sameRow 2 72 264),.base (.sameRow 2 72 320)]
private theorem ok584 : sourceBatch canon pool i pins db 584 t584=true := by decide +kernel
theorem src592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 592 := sourceExtend h (src584 h) ok584
private def t592 : Array Src := #[.base (.sameRow 2 72 520),.base (.sameRow 2 72 576),.base (.sameRow 2 80 96),.base (.sameRow 2 80 144),.base (.sameRow 2 80 192),.base (.sameRow 2 80 272),.base (.sameRow 2 80 320),.base (.sameRow 2 80 528)]
private theorem ok592 : sourceBatch canon pool i pins db 592 t592=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src592 h) ok592
private def t600 : Array Src := #[.base (.sameRow 2 80 576),.base (.sameRow 2 96 160),.base (.sameRow 2 96 192),.base (.sameRow 2 96 288),.base (.sameRow 2 96 320),.base (.sameRow 2 96 544),.base (.sameRow 2 96 576),.base (.sameRow 2 129 136)]
private theorem ok600 : sourceBatch canon pool i pins db 600 t600=true := by decide +kernel
theorem src608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 608 := sourceExtend h (src600 h) ok600
private def t608 : Array Src := #[.base (.sameRow 2 129 144),.base (.sameRow 2 129 160),.base (.sameRow 2 129 192),.base (.sameRow 2 129 384),.base (.sameRow 2 130 136),.base (.sameRow 2 130 144),.base (.sameRow 2 130 160),.base (.sameRow 2 130 192)]
private theorem ok608 : sourceBatch canon pool i pins db 608 t608=true := by decide +kernel
theorem src616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 616 := sourceExtend h (src608 h) ok608
private def t616 : Array Src := #[.base (.sameRow 2 130 384),.base (.sameRow 2 132 136),.base (.sameRow 2 132 144),.base (.sameRow 2 132 160),.base (.sameRow 2 132 192),.base (.sameRow 2 132 260),.base (.sameRow 2 132 384),.base (.sameRow 2 132 516)]
private theorem ok616 : sourceBatch canon pool i pins db 616 t616=true := by decide +kernel
theorem src624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 624 := sourceExtend h (src616 h) ok616
private def t624 : Array Src := #[.base (.sameRow 2 132 640),.base (.sameRow 2 136 144),.base (.sameRow 2 136 160),.base (.sameRow 2 136 192),.base (.sameRow 2 136 264),.base (.sameRow 2 136 384),.base (.sameRow 2 136 520),.base (.sameRow 2 136 640)]
private theorem ok624 : sourceBatch canon pool i pins db 624 t624=true := by decide +kernel
theorem src632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 632 := sourceExtend h (src624 h) ok624
private def t632 : Array Src := #[.base (.sameRow 2 144 160),.base (.sameRow 2 144 192),.base (.sameRow 2 144 272),.base (.sameRow 2 144 384),.base (.sameRow 2 144 528),.base (.sameRow 2 144 640),.base (.sameRow 2 160 192),.base (.sameRow 2 160 288)]
private theorem ok632 : sourceBatch canon pool i pins db 632 t632=true := by decide +kernel
theorem src640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 640 := sourceExtend h (src632 h) ok632
end FiveSorted
