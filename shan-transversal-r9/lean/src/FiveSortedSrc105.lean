import FiveSortedSrc104

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6720 : Array Src := #[.base (.forbidden [(2,96),(0,264),(3,640)]),.base (.forbidden [(2,96),(1,264),(3,640)]),.base (.forbidden [(0,96),(1,272),(2,514)]),.base (.forbidden [(0,96),(1,272),(3,514)]),.base (.forbidden [(0,96),(2,272),(3,514)]),.base (.forbidden [(0,96),(3,272),(1,514)]),.base (.forbidden [(0,96),(3,272),(2,514)]),.base (.forbidden [(1,96),(0,272),(2,514)])]
private theorem ok6720 : sourceBatch canon pool i pins db 6720 t6720=true := by decide +kernel
theorem src6728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6728 := sourceExtend h (src6720 h) ok6720
private def t6728 : Array Src := #[.base (.forbidden [(1,96),(0,272),(3,514)]),.base (.forbidden [(1,96),(2,272),(0,514)]),.base (.forbidden [(1,96),(2,272),(3,514)]),.base (.forbidden [(1,96),(3,272),(0,514)]),.base (.forbidden [(1,96),(3,272),(2,514)]),.base (.forbidden [(2,96),(0,272),(1,514)]),.base (.forbidden [(2,96),(0,272),(3,514)]),.base (.forbidden [(2,96),(1,272),(3,514)])]
private theorem ok6728 : sourceBatch canon pool i pins db 6728 t6728=true := by decide +kernel
theorem src6736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6736 := sourceExtend h (src6728 h) ok6728
private def t6736 : Array Src := #[.base (.forbidden [(2,96),(3,272),(0,514)]),.base (.forbidden [(2,96),(3,272),(1,514)]),.base (.forbidden [(3,96),(0,272),(1,514)]),.base (.forbidden [(3,96),(0,272),(2,514)]),.base (.forbidden [(3,96),(1,272),(0,514)]),.base (.forbidden [(3,96),(1,272),(2,514)]),.base (.forbidden [(3,96),(2,272),(0,514)]),.base (.forbidden [(3,96),(2,272),(1,514)])]
private theorem ok6736 : sourceBatch canon pool i pins db 6736 t6736=true := by decide +kernel
theorem src6744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6744 := sourceExtend h (src6736 h) ok6736
private def t6744 : Array Src := #[.base (.forbidden [(0,96),(1,272),(3,640)]),.base (.forbidden [(0,96),(2,272),(3,640)]),.base (.forbidden [(1,96),(0,272),(3,640)]),.base (.forbidden [(1,96),(2,272),(3,640)]),.base (.forbidden [(2,96),(0,272),(3,640)]),.base (.forbidden [(2,96),(1,272),(3,640)]),.base (.forbidden [(0,96),(2,384),(1,513)]),.base (.forbidden [(0,96),(2,384),(3,513)])]
private theorem ok6744 : sourceBatch canon pool i pins db 6744 t6744=true := by decide +kernel
theorem src6752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6752 := sourceExtend h (src6744 h) ok6744
private def t6752 : Array Src := #[.base (.forbidden [(0,96),(3,384),(1,513)]),.base (.forbidden [(0,96),(3,384),(2,513)]),.base (.forbidden [(1,96),(2,384),(0,513)]),.base (.forbidden [(1,96),(2,384),(3,513)]),.base (.forbidden [(1,96),(3,384),(0,513)]),.base (.forbidden [(1,96),(3,384),(2,513)]),.base (.forbidden [(2,96),(3,384),(0,513)]),.base (.forbidden [(2,96),(3,384),(1,513)])]
private theorem ok6752 : sourceBatch canon pool i pins db 6752 t6752=true := by decide +kernel
theorem src6760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6760 := sourceExtend h (src6752 h) ok6752
private def t6760 : Array Src := #[.base (.forbidden [(3,96),(2,384),(0,513)]),.base (.forbidden [(3,96),(2,384),(1,513)]),.base (.forbidden [(0,96),(2,384),(1,514)]),.base (.forbidden [(0,96),(2,384),(3,514)]),.base (.forbidden [(0,96),(3,384),(1,514)]),.base (.forbidden [(0,96),(3,384),(2,514)]),.base (.forbidden [(1,96),(2,384),(0,514)]),.base (.forbidden [(1,96),(2,384),(3,514)])]
private theorem ok6760 : sourceBatch canon pool i pins db 6760 t6760=true := by decide +kernel
theorem src6768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6768 := sourceExtend h (src6760 h) ok6760
private def t6768 : Array Src := #[.base (.forbidden [(1,96),(3,384),(0,514)]),.base (.forbidden [(1,96),(3,384),(2,514)]),.base (.forbidden [(2,96),(3,384),(0,514)]),.base (.forbidden [(2,96),(3,384),(1,514)]),.base (.forbidden [(3,96),(2,384),(0,514)]),.base (.forbidden [(3,96),(2,384),(1,514)]),.base (.forbidden [(0,96),(2,384),(1,520)]),.base (.forbidden [(0,96),(2,384),(3,520)])]
private theorem ok6768 : sourceBatch canon pool i pins db 6768 t6768=true := by decide +kernel
theorem src6776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6776 := sourceExtend h (src6768 h) ok6768
private def t6776 : Array Src := #[.base (.forbidden [(0,96),(3,384),(1,520)]),.base (.forbidden [(0,96),(3,384),(2,520)]),.base (.forbidden [(1,96),(2,384),(0,520)]),.base (.forbidden [(1,96),(2,384),(3,520)]),.base (.forbidden [(1,96),(3,384),(0,520)]),.base (.forbidden [(1,96),(3,384),(2,520)]),.base (.forbidden [(2,96),(3,384),(0,520)]),.base (.forbidden [(2,96),(3,384),(1,520)])]
private theorem ok6776 : sourceBatch canon pool i pins db 6776 t6776=true := by decide +kernel
theorem src6784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6784 := sourceExtend h (src6776 h) ok6776
end FiveSorted
