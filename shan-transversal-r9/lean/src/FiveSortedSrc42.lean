import FiveSortedSrc41

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2688 : Array Src := #[.base (.forbidden [(0,24),(2,36),(3,768)]),.base (.forbidden [(0,24),(3,36),(1,768)]),.base (.forbidden [(0,24),(3,36),(2,768)]),.base (.forbidden [(1,24),(2,36),(0,768)]),.base (.forbidden [(1,24),(3,36),(0,768)]),.base (.forbidden [(1,24),(3,36),(2,768)]),.base (.forbidden [(2,24),(0,36),(1,768)]),.base (.forbidden [(2,24),(1,36),(0,768)])]
private theorem ok2688 : sourceBatch canon pool i pins db 2688 t2688=true := by decide +kernel
theorem src2696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2696 := sourceExtend h (src2688 h) ok2688
private def t2696 : Array Src := #[.base (.forbidden [(2,24),(3,36),(0,768)]),.base (.forbidden [(2,24),(3,36),(1,768)]),.base (.forbidden [(3,24),(0,36),(1,768)]),.base (.forbidden [(3,24),(0,36),(2,768)]),.base (.forbidden [(3,24),(1,36),(0,768)]),.base (.forbidden [(3,24),(1,36),(2,768)]),.base (.forbidden [(3,24),(2,36),(0,768)]),.base (.forbidden [(3,24),(2,36),(1,768)])]
private theorem ok2696 : sourceBatch canon pool i pins db 2696 t2696=true := by decide +kernel
theorem src2704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2704 := sourceExtend h (src2696 h) ok2696
private def t2704 : Array Src := #[.base (.forbidden [(0,24),(2,67),(1,132)]),.base (.forbidden [(0,24),(3,67),(2,132)]),.base (.forbidden [(1,24),(2,67),(0,132)]),.base (.forbidden [(1,24),(3,67),(2,132)]),.base (.forbidden [(2,24),(1,67),(0,132)]),.base (.forbidden [(2,24),(3,67),(0,132)]),.base (.forbidden [(2,24),(3,67),(1,132)]),.base (.forbidden [(3,24),(1,67),(0,132)])]
private theorem ok2704 : sourceBatch canon pool i pins db 2704 t2704=true := by decide +kernel
theorem src2712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2712 := sourceExtend h (src2704 h) ok2704
private def t2712 : Array Src := #[.base (.forbidden [(3,24),(2,67),(1,132)]),.base (.forbidden [(0,24),(1,67),(2,160)]),.base (.forbidden [(0,24),(2,67),(1,160)]),.base (.forbidden [(0,24),(3,67),(1,160)]),.base (.forbidden [(0,24),(3,67),(2,160)]),.base (.forbidden [(1,24),(3,67),(2,160)]),.base (.forbidden [(2,24),(0,67),(1,160)]),.base (.forbidden [(2,24),(3,67),(0,160)])]
private theorem ok2712 : sourceBatch canon pool i pins db 2712 t2712=true := by decide +kernel
theorem src2720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2720 := sourceExtend h (src2712 h) ok2712
private def t2720 : Array Src := #[.base (.forbidden [(2,24),(3,67),(1,160)]),.base (.forbidden [(3,24),(0,67),(1,160)]),.base (.forbidden [(3,24),(0,67),(2,160)]),.base (.forbidden [(3,24),(1,67),(2,160)]),.base (.forbidden [(3,24),(2,67),(1,160)]),.base (.forbidden [(0,24),(2,67),(1,260)]),.base (.forbidden [(0,24),(3,67),(1,260)]),.base (.forbidden [(0,24),(3,67),(2,260)])]
private theorem ok2720 : sourceBatch canon pool i pins db 2720 t2720=true := by decide +kernel
theorem src2728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2728 := sourceExtend h (src2720 h) ok2720
private def t2728 : Array Src := #[.base (.forbidden [(1,24),(2,67),(0,260)]),.base (.forbidden [(1,24),(3,67),(2,260)]),.base (.forbidden [(2,24),(1,67),(0,260)]),.base (.forbidden [(2,24),(3,67),(0,260)]),.base (.forbidden [(3,24),(1,67),(0,260)]),.base (.forbidden [(3,24),(1,67),(2,260)]),.base (.forbidden [(3,24),(2,67),(0,260)]),.base (.forbidden [(3,24),(2,67),(1,260)])]
private theorem ok2728 : sourceBatch canon pool i pins db 2728 t2728=true := by decide +kernel
theorem src2736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2736 := sourceExtend h (src2728 h) ok2728
private def t2736 : Array Src := #[.base (.forbidden [(0,24),(1,67),(2,288)]),.base (.forbidden [(0,24),(2,67),(1,288)]),.base (.forbidden [(0,24),(3,67),(2,288)]),.base (.forbidden [(1,24),(2,67),(0,288)]),.base (.forbidden [(1,24),(2,67),(3,288)]),.base (.forbidden [(1,24),(3,67),(2,288)]),.base (.forbidden [(2,24),(3,67),(1,288)]),.base (.forbidden [(3,24),(1,67),(0,288)])]
private theorem ok2736 : sourceBatch canon pool i pins db 2736 t2736=true := by decide +kernel
theorem src2744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2744 := sourceExtend h (src2736 h) ok2736
private def t2744 : Array Src := #[.base (.forbidden [(3,24),(1,67),(2,288)]),.base (.forbidden [(3,24),(2,67),(0,288)]),.base (.forbidden [(0,24),(1,67),(2,384)]),.base (.forbidden [(0,24),(1,67),(3,384)]),.base (.forbidden [(0,24),(2,67),(3,384)]),.base (.forbidden [(0,24),(3,67),(2,384)]),.base (.forbidden [(1,24),(0,67),(2,384)]),.base (.forbidden [(1,24),(0,67),(3,384)])]
private theorem ok2744 : sourceBatch canon pool i pins db 2744 t2744=true := by decide +kernel
theorem src2752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2752 := sourceExtend h (src2744 h) ok2744
end FiveSorted
