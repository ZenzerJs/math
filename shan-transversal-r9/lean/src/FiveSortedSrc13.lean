import FiveSortedSrc12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t832 : Array Src := #[.base (.sameRow 3 96 320),.base (.sameRow 3 96 544),.base (.sameRow 3 96 576),.base (.sameRow 3 129 144),.base (.sameRow 3 129 192),.base (.sameRow 3 129 384),.base (.sameRow 3 129 640),.base (.sameRow 3 130 192)]
private theorem ok832 : sourceBatch canon pool i pins db 832 t832=true := by decide +kernel
theorem src840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 840 := sourceExtend h (src832 h) ok832
private def t840 : Array Src := #[.base (.sameRow 3 130 258),.base (.sameRow 3 130 384),.base (.sameRow 3 130 640),.base (.sameRow 3 132 136),.base (.sameRow 3 132 160),.base (.sameRow 3 132 192),.base (.sameRow 3 132 260),.base (.sameRow 3 132 384)]
private theorem ok840 : sourceBatch canon pool i pins db 840 t840=true := by decide +kernel
theorem src848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 848 := sourceExtend h (src840 h) ok840
private def t848 : Array Src := #[.base (.sameRow 3 132 516),.base (.sameRow 3 132 640),.base (.sameRow 3 136 144),.base (.sameRow 3 136 160),.base (.sameRow 3 136 192),.base (.sameRow 3 136 264),.base (.sameRow 3 136 384),.base (.sameRow 3 136 520)]
private theorem ok848 : sourceBatch canon pool i pins db 848 t848=true := by decide +kernel
theorem src856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 856 := sourceExtend h (src848 h) ok848
private def t856 : Array Src := #[.base (.sameRow 3 136 640),.base (.sameRow 3 144 160),.base (.sameRow 3 144 192),.base (.sameRow 3 144 272),.base (.sameRow 3 144 384),.base (.sameRow 3 144 528),.base (.sameRow 3 144 640),.base (.sameRow 3 160 192)]
private theorem ok856 : sourceBatch canon pool i pins db 856 t856=true := by decide +kernel
theorem src864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 864 := sourceExtend h (src856 h) ok856
private def t864 : Array Src := #[.base (.sameRow 3 160 288),.base (.sameRow 3 160 384),.base (.sameRow 3 160 544),.base (.sameRow 3 160 640),.base (.sameRow 3 192 320),.base (.sameRow 3 192 384),.base (.sameRow 3 192 576),.base (.sameRow 3 192 640)]
private theorem ok864 : sourceBatch canon pool i pins db 864 t864=true := by decide +kernel
theorem src872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 872 := sourceExtend h (src864 h) ok864
private def t872 : Array Src := #[.base (.sameRow 3 257 258),.base (.sameRow 3 257 260),.base (.sameRow 3 257 264),.base (.sameRow 3 257 272),.base (.sameRow 3 257 288),.base (.sameRow 3 257 320),.base (.sameRow 3 257 384),.base (.sameRow 3 257 513)]
private theorem ok872 : sourceBatch canon pool i pins db 872 t872=true := by decide +kernel
theorem src880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 880 := sourceExtend h (src872 h) ok872
private def t880 : Array Src := #[.base (.sameRow 3 257 768),.base (.sameRow 3 258 260),.base (.sameRow 3 258 264),.base (.sameRow 3 258 272),.base (.sameRow 3 258 288),.base (.sameRow 3 258 320),.base (.sameRow 3 258 384),.base (.sameRow 3 258 514)]
private theorem ok880 : sourceBatch canon pool i pins db 880 t880=true := by decide +kernel
theorem src888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 888 := sourceExtend h (src880 h) ok880
private def t888 : Array Src := #[.base (.sameRow 3 258 768),.base (.sameRow 3 260 264),.base (.sameRow 3 260 272),.base (.sameRow 3 260 288),.base (.sameRow 3 260 320),.base (.sameRow 3 260 384),.base (.sameRow 3 260 516),.base (.sameRow 3 260 768)]
private theorem ok888 : sourceBatch canon pool i pins db 888 t888=true := by decide +kernel
theorem src896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 896 := sourceExtend h (src888 h) ok888
end FiveSorted
