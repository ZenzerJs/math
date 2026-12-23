import FiveSortedSrc42

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2752 : Array Src := #[.base (.forbidden [(1,24),(2,67),(3,384)]),.base (.forbidden [(1,24),(3,67),(2,384)]),.base (.forbidden [(2,24),(0,67),(3,384)]),.base (.forbidden [(2,24),(1,67),(3,384)]),.base (.forbidden [(3,24),(0,67),(2,384)]),.base (.forbidden [(3,24),(1,67),(2,384)]),.base (.forbidden [(0,24),(1,67),(2,516)]),.base (.forbidden [(0,24),(1,67),(3,516)])]
private theorem ok2752 : sourceBatch canon pool i pins db 2752 t2752=true := by decide +kernel
theorem src2760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2760 := sourceExtend h (src2752 h) ok2752
private def t2760 : Array Src := #[.base (.forbidden [(0,24),(3,67),(1,516)]),.base (.forbidden [(1,24),(2,67),(0,516)]),.base (.forbidden [(3,24),(0,67),(1,516)]),.base (.forbidden [(3,24),(1,67),(0,516)]),.base (.forbidden [(3,24),(1,67),(2,516)]),.base (.forbidden [(0,24),(1,67),(3,544)]),.base (.forbidden [(0,24),(2,67),(1,544)]),.base (.forbidden [(0,24),(2,67),(3,544)])]
private theorem ok2760 : sourceBatch canon pool i pins db 2760 t2760=true := by decide +kernel
theorem src2768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2768 := sourceExtend h (src2760 h) ok2760
private def t2768 : Array Src := #[.base (.forbidden [(0,24),(3,67),(1,544)]),.base (.forbidden [(0,24),(3,67),(2,544)]),.base (.forbidden [(1,24),(3,67),(0,544)]),.base (.forbidden [(1,24),(3,67),(2,544)]),.base (.forbidden [(3,24),(1,67),(0,544)]),.base (.forbidden [(3,24),(1,67),(2,544)]),.base (.forbidden [(3,24),(2,67),(1,544)]),.base (.forbidden [(0,24),(1,67),(3,640)])]
private theorem ok2768 : sourceBatch canon pool i pins db 2768 t2768=true := by decide +kernel
theorem src2776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2776 := sourceExtend h (src2768 h) ok2768
private def t2776 : Array Src := #[.base (.forbidden [(0,24),(2,67),(3,640)]),.base (.forbidden [(1,24),(0,67),(3,640)]),.base (.forbidden [(1,24),(2,67),(3,640)]),.base (.forbidden [(2,24),(0,67),(3,640)]),.base (.forbidden [(2,24),(1,67),(3,640)]),.base (.forbidden [(0,24),(2,67),(1,768)]),.base (.forbidden [(0,24),(2,67),(3,768)]),.base (.forbidden [(0,24),(3,67),(1,768)])]
private theorem ok2776 : sourceBatch canon pool i pins db 2776 t2776=true := by decide +kernel
theorem src2784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2784 := sourceExtend h (src2776 h) ok2776
private def t2784 : Array Src := #[.base (.forbidden [(1,24),(2,67),(0,768)]),.base (.forbidden [(1,24),(3,67),(0,768)]),.base (.forbidden [(2,24),(0,67),(1,768)]),.base (.forbidden [(2,24),(3,67),(0,768)]),.base (.forbidden [(2,24),(3,67),(1,768)]),.base (.forbidden [(3,24),(0,67),(1,768)]),.base (.forbidden [(3,24),(1,67),(0,768)]),.base (.forbidden [(3,24),(1,67),(2,768)])]
private theorem ok2784 : sourceBatch canon pool i pins db 2784 t2784=true := by decide +kernel
theorem src2792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2792 := sourceExtend h (src2784 h) ok2784
private def t2792 : Array Src := #[.base (.forbidden [(3,24),(2,67),(0,768)]),.base (.forbidden [(3,24),(2,67),(1,768)]),.base (.forbidden [(0,24),(1,132),(2,288)]),.base (.forbidden [(0,24),(1,132),(3,288)]),.base (.forbidden [(0,24),(2,132),(1,288)]),.base (.forbidden [(0,24),(2,132),(3,288)]),.base (.forbidden [(1,24),(0,132),(2,288)]),.base (.forbidden [(1,24),(0,132),(3,288)])]
private theorem ok2792 : sourceBatch canon pool i pins db 2792 t2792=true := by decide +kernel
theorem src2800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2800 := sourceExtend h (src2792 h) ok2792
private def t2800 : Array Src := #[.base (.forbidden [(1,24),(2,132),(0,288)]),.base (.forbidden [(1,24),(2,132),(3,288)]),.base (.forbidden [(2,24),(0,132),(1,288)]),.base (.forbidden [(2,24),(0,132),(3,288)]),.base (.forbidden [(2,24),(1,132),(0,288)]),.base (.forbidden [(2,24),(1,132),(3,288)]),.base (.forbidden [(3,24),(0,132),(1,288)]),.base (.forbidden [(3,24),(0,132),(2,288)])]
private theorem ok2800 : sourceBatch canon pool i pins db 2800 t2800=true := by decide +kernel
theorem src2808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2808 := sourceExtend h (src2800 h) ok2800
private def t2808 : Array Src := #[.base (.forbidden [(3,24),(1,132),(0,288)]),.base (.forbidden [(3,24),(1,132),(2,288)]),.base (.forbidden [(3,24),(2,132),(0,288)]),.base (.forbidden [(3,24),(2,132),(1,288)]),.base (.forbidden [(0,24),(1,132),(2,544)]),.base (.forbidden [(0,24),(1,132),(3,544)]),.base (.forbidden [(0,24),(2,132),(1,544)]),.base (.forbidden [(0,24),(2,132),(3,544)])]
private theorem ok2808 : sourceBatch canon pool i pins db 2808 t2808=true := by decide +kernel
theorem src2816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2816 := sourceExtend h (src2808 h) ok2808
end FiveSorted
