import FiveSortedSrc24

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1600 : Array Src := #[.base (.forbidden [(2,13),(1,160),(3,768)]),.base (.forbidden [(2,13),(3,160),(0,768)]),.base (.forbidden [(2,13),(3,160),(1,768)]),.base (.forbidden [(3,13),(0,160),(1,768)]),.base (.forbidden [(3,13),(1,160),(0,768)]),.base (.forbidden [(3,13),(1,160),(2,768)]),.base (.forbidden [(3,13),(2,160),(0,768)]),.base (.forbidden [(3,13),(2,160),(1,768)])]
private theorem ok1600 : sourceBatch canon pool i pins db 1600 t1600=true := by decide +kernel
theorem src1608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1608 := sourceExtend h (src1600 h) ok1600
private def t1608 : Array Src := #[.base (.forbidden [(0,13),(1,192),(3,258)]),.base (.forbidden [(0,13),(2,192),(1,258)]),.base (.forbidden [(0,13),(2,192),(3,258)]),.base (.forbidden [(0,13),(3,192),(1,258)]),.base (.forbidden [(0,13),(3,192),(2,258)]),.base (.forbidden [(1,13),(2,192),(0,258)]),.base (.forbidden [(1,13),(2,192),(3,258)]),.base (.forbidden [(1,13),(3,192),(0,258)])]
private theorem ok1608 : sourceBatch canon pool i pins db 1608 t1608=true := by decide +kernel
theorem src1616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1616 := sourceExtend h (src1608 h) ok1608
private def t1616 : Array Src := #[.base (.forbidden [(1,13),(3,192),(2,258)]),.base (.forbidden [(2,13),(1,192),(0,258)]),.base (.forbidden [(2,13),(1,192),(3,258)]),.base (.forbidden [(2,13),(3,192),(0,258)]),.base (.forbidden [(2,13),(3,192),(1,258)]),.base (.forbidden [(3,13),(1,192),(0,258)]),.base (.forbidden [(3,13),(2,192),(0,258)]),.base (.forbidden [(3,13),(2,192),(1,258)])]
private theorem ok1616 : sourceBatch canon pool i pins db 1616 t1616=true := by decide +kernel
theorem src1624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1624 := sourceExtend h (src1616 h) ok1616
private def t1624 : Array Src := #[.base (.forbidden [(0,13),(1,192),(3,272)]),.base (.forbidden [(0,13),(2,192),(1,272)]),.base (.forbidden [(0,13),(2,192),(3,272)]),.base (.forbidden [(0,13),(3,192),(1,272)]),.base (.forbidden [(0,13),(3,192),(2,272)]),.base (.forbidden [(1,13),(2,192),(0,272)]),.base (.forbidden [(1,13),(2,192),(3,272)]),.base (.forbidden [(1,13),(3,192),(0,272)])]
private theorem ok1624 : sourceBatch canon pool i pins db 1624 t1624=true := by decide +kernel
theorem src1632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1632 := sourceExtend h (src1624 h) ok1624
private def t1632 : Array Src := #[.base (.forbidden [(1,13),(3,192),(2,272)]),.base (.forbidden [(2,13),(1,192),(3,272)]),.base (.forbidden [(2,13),(3,192),(0,272)]),.base (.forbidden [(2,13),(3,192),(1,272)]),.base (.forbidden [(3,13),(1,192),(0,272)]),.base (.forbidden [(3,13),(2,192),(0,272)]),.base (.forbidden [(3,13),(2,192),(1,272)]),.base (.forbidden [(0,13),(1,192),(3,288)])]
private theorem ok1632 : sourceBatch canon pool i pins db 1632 t1632=true := by decide +kernel
theorem src1640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1640 := sourceExtend h (src1632 h) ok1632
private def t1640 : Array Src := #[.base (.forbidden [(0,13),(2,192),(1,288)]),.base (.forbidden [(0,13),(2,192),(3,288)]),.base (.forbidden [(0,13),(3,192),(1,288)]),.base (.forbidden [(0,13),(3,192),(2,288)]),.base (.forbidden [(1,13),(2,192),(0,288)]),.base (.forbidden [(1,13),(2,192),(3,288)]),.base (.forbidden [(1,13),(3,192),(0,288)]),.base (.forbidden [(1,13),(3,192),(2,288)])]
private theorem ok1640 : sourceBatch canon pool i pins db 1640 t1640=true := by decide +kernel
theorem src1648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1648 := sourceExtend h (src1640 h) ok1640
private def t1648 : Array Src := #[.base (.forbidden [(2,13),(1,192),(0,288)]),.base (.forbidden [(2,13),(1,192),(3,288)]),.base (.forbidden [(2,13),(3,192),(0,288)]),.base (.forbidden [(2,13),(3,192),(1,288)]),.base (.forbidden [(3,13),(1,192),(0,288)]),.base (.forbidden [(3,13),(2,192),(0,288)]),.base (.forbidden [(3,13),(2,192),(1,288)]),.base (.forbidden [(0,13),(1,192),(2,514)])]
private theorem ok1648 : sourceBatch canon pool i pins db 1648 t1648=true := by decide +kernel
theorem src1656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1656 := sourceExtend h (src1648 h) ok1648
private def t1656 : Array Src := #[.base (.forbidden [(0,13),(2,192),(1,514)]),.base (.forbidden [(0,13),(2,192),(3,514)]),.base (.forbidden [(0,13),(3,192),(1,514)]),.base (.forbidden [(0,13),(3,192),(2,514)]),.base (.forbidden [(1,13),(2,192),(0,514)]),.base (.forbidden [(1,13),(2,192),(3,514)]),.base (.forbidden [(1,13),(3,192),(0,514)]),.base (.forbidden [(1,13),(3,192),(2,514)])]
private theorem ok1656 : sourceBatch canon pool i pins db 1656 t1656=true := by decide +kernel
theorem src1664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1664 := sourceExtend h (src1656 h) ok1656
end FiveSorted
