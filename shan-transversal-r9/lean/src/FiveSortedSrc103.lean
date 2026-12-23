import FiveSortedSrc102

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6592 : Array Src := #[.base (.forbidden [(3,96),(1,144),(0,258)]),.base (.forbidden [(3,96),(1,144),(2,258)]),.base (.forbidden [(3,96),(2,144),(0,258)]),.base (.forbidden [(3,96),(2,144),(1,258)]),.base (.forbidden [(0,96),(1,144),(2,514)]),.base (.forbidden [(0,96),(1,144),(3,514)]),.base (.forbidden [(0,96),(2,144),(1,514)]),.base (.forbidden [(0,96),(2,144),(3,514)])]
private theorem ok6592 : sourceBatch canon pool i pins db 6592 t6592=true := by decide +kernel
theorem src6600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6600 := sourceExtend h (src6592 h) ok6592
private def t6600 : Array Src := #[.base (.forbidden [(0,96),(3,144),(1,514)]),.base (.forbidden [(0,96),(3,144),(2,514)]),.base (.forbidden [(1,96),(0,144),(2,514)]),.base (.forbidden [(1,96),(0,144),(3,514)]),.base (.forbidden [(1,96),(2,144),(0,514)]),.base (.forbidden [(1,96),(2,144),(3,514)]),.base (.forbidden [(1,96),(3,144),(0,514)]),.base (.forbidden [(1,96),(3,144),(2,514)])]
private theorem ok6600 : sourceBatch canon pool i pins db 6600 t6600=true := by decide +kernel
theorem src6608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6608 := sourceExtend h (src6600 h) ok6600
private def t6608 : Array Src := #[.base (.forbidden [(2,96),(0,144),(1,514)]),.base (.forbidden [(2,96),(1,144),(0,514)]),.base (.forbidden [(2,96),(3,144),(0,514)]),.base (.forbidden [(2,96),(3,144),(1,514)]),.base (.forbidden [(3,96),(0,144),(1,514)]),.base (.forbidden [(3,96),(0,144),(2,514)]),.base (.forbidden [(3,96),(1,144),(0,514)]),.base (.forbidden [(3,96),(1,144),(2,514)])]
private theorem ok6608 : sourceBatch canon pool i pins db 6608 t6608=true := by decide +kernel
theorem src6616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6616 := sourceExtend h (src6608 h) ok6608
private def t6616 : Array Src := #[.base (.forbidden [(3,96),(2,144),(0,514)]),.base (.forbidden [(3,96),(2,144),(1,514)]),.base (.forbidden [(0,96),(1,144),(2,768)]),.base (.forbidden [(0,96),(1,144),(3,768)]),.base (.forbidden [(0,96),(2,144),(1,768)]),.base (.forbidden [(0,96),(2,144),(3,768)]),.base (.forbidden [(1,96),(2,144),(0,768)]),.base (.forbidden [(1,96),(2,144),(3,768)])]
private theorem ok6616 : sourceBatch canon pool i pins db 6616 t6616=true := by decide +kernel
theorem src6624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6624 := sourceExtend h (src6616 h) ok6616
private def t6624 : Array Src := #[.base (.forbidden [(1,96),(3,144),(0,768)]),.base (.forbidden [(2,96),(0,144),(1,768)]),.base (.forbidden [(2,96),(1,144),(0,768)]),.base (.forbidden [(2,96),(3,144),(0,768)]),.base (.forbidden [(2,96),(3,144),(1,768)]),.base (.forbidden [(3,96),(0,144),(1,768)]),.base (.forbidden [(3,96),(0,144),(2,768)]),.base (.forbidden [(3,96),(1,144),(0,768)])]
private theorem ok6624 : sourceBatch canon pool i pins db 6624 t6624=true := by decide +kernel
theorem src6632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6632 := sourceExtend h (src6624 h) ok6624
private def t6632 : Array Src := #[.base (.forbidden [(3,96),(1,144),(2,768)]),.base (.forbidden [(3,96),(2,144),(0,768)]),.base (.forbidden [(3,96),(2,144),(1,768)]),.base (.forbidden [(0,96),(1,257),(2,520)]),.base (.forbidden [(0,96),(1,257),(3,520)]),.base (.forbidden [(0,96),(2,257),(1,520)]),.base (.forbidden [(0,96),(2,257),(3,520)]),.base (.forbidden [(0,96),(3,257),(1,520)])]
private theorem ok6632 : sourceBatch canon pool i pins db 6632 t6632=true := by decide +kernel
theorem src6640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6640 := sourceExtend h (src6632 h) ok6632
private def t6640 : Array Src := #[.base (.forbidden [(0,96),(3,257),(2,520)]),.base (.forbidden [(1,96),(0,257),(2,520)]),.base (.forbidden [(1,96),(0,257),(3,520)]),.base (.forbidden [(1,96),(2,257),(0,520)]),.base (.forbidden [(1,96),(2,257),(3,520)]),.base (.forbidden [(1,96),(3,257),(0,520)]),.base (.forbidden [(1,96),(3,257),(2,520)]),.base (.forbidden [(2,96),(0,257),(1,520)])]
private theorem ok6640 : sourceBatch canon pool i pins db 6640 t6640=true := by decide +kernel
theorem src6648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6648 := sourceExtend h (src6640 h) ok6640
private def t6648 : Array Src := #[.base (.forbidden [(2,96),(0,257),(3,520)]),.base (.forbidden [(2,96),(1,257),(0,520)]),.base (.forbidden [(2,96),(1,257),(3,520)]),.base (.forbidden [(2,96),(3,257),(0,520)]),.base (.forbidden [(2,96),(3,257),(1,520)]),.base (.forbidden [(3,96),(0,257),(2,520)]),.base (.forbidden [(3,96),(1,257),(0,520)]),.base (.forbidden [(3,96),(1,257),(2,520)])]
private theorem ok6648 : sourceBatch canon pool i pins db 6648 t6648=true := by decide +kernel
theorem src6656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6656 := sourceExtend h (src6648 h) ok6648
end FiveSorted
