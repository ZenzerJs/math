import FiveSortedSrc74

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4800 : Array Src := #[.base (.forbidden [(2,67),(1,132),(0,272)]),.base (.forbidden [(2,67),(1,132),(3,272)]),.base (.forbidden [(2,67),(3,132),(1,272)]),.base (.forbidden [(3,67),(0,132),(1,272)]),.base (.forbidden [(3,67),(1,132),(0,272)]),.base (.forbidden [(3,67),(1,132),(2,272)]),.base (.forbidden [(3,67),(2,132),(0,272)]),.base (.forbidden [(3,67),(2,132),(1,272)])]
private theorem ok4800 : sourceBatch canon pool i pins db 4800 t4800=true := by decide +kernel
theorem src4808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4808 := sourceExtend h (src4800 h) ok4800
private def t4808 : Array Src := #[.base (.forbidden [(0,67),(1,132),(2,288)]),.base (.forbidden [(1,67),(0,132),(2,288)]),.base (.forbidden [(1,67),(0,132),(3,288)]),.base (.forbidden [(2,67),(0,132),(1,288)]),.base (.forbidden [(2,67),(1,132),(0,288)]),.base (.forbidden [(2,67),(1,132),(3,288)]),.base (.forbidden [(3,67),(0,132),(1,288)]),.base (.forbidden [(3,67),(0,132),(2,288)])]
private theorem ok4808 : sourceBatch canon pool i pins db 4808 t4808=true := by decide +kernel
theorem src4816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4816 := sourceExtend h (src4808 h) ok4808
private def t4816 : Array Src := #[.base (.forbidden [(3,67),(1,132),(0,288)]),.base (.forbidden [(3,67),(1,132),(2,288)]),.base (.forbidden [(3,67),(2,132),(0,288)]),.base (.forbidden [(3,67),(2,132),(1,288)]),.base (.forbidden [(0,67),(1,132),(2,520)]),.base (.forbidden [(1,67),(0,132),(2,520)]),.base (.forbidden [(1,67),(0,132),(3,520)]),.base (.forbidden [(1,67),(3,132),(0,520)])]
private theorem ok4816 : sourceBatch canon pool i pins db 4816 t4816=true := by decide +kernel
theorem src4824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4824 := sourceExtend h (src4816 h) ok4816
private def t4824 : Array Src := #[.base (.forbidden [(2,67),(0,132),(1,520)]),.base (.forbidden [(2,67),(0,132),(3,520)]),.base (.forbidden [(2,67),(1,132),(0,520)]),.base (.forbidden [(2,67),(1,132),(3,520)]),.base (.forbidden [(2,67),(3,132),(0,520)]),.base (.forbidden [(2,67),(3,132),(1,520)]),.base (.forbidden [(3,67),(0,132),(2,520)]),.base (.forbidden [(3,67),(1,132),(0,520)])]
private theorem ok4824 : sourceBatch canon pool i pins db 4824 t4824=true := by decide +kernel
theorem src4832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4832 := sourceExtend h (src4824 h) ok4824
private def t4832 : Array Src := #[.base (.forbidden [(3,67),(1,132),(2,520)]),.base (.forbidden [(3,67),(2,132),(0,520)]),.base (.forbidden [(3,67),(2,132),(1,520)]),.base (.forbidden [(0,67),(1,132),(2,528)]),.base (.forbidden [(1,67),(0,132),(2,528)]),.base (.forbidden [(1,67),(0,132),(3,528)]),.base (.forbidden [(2,67),(0,132),(1,528)]),.base (.forbidden [(2,67),(0,132),(3,528)])]
private theorem ok4832 : sourceBatch canon pool i pins db 4832 t4832=true := by decide +kernel
theorem src4840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4840 := sourceExtend h (src4832 h) ok4832
private def t4840 : Array Src := #[.base (.forbidden [(2,67),(1,132),(0,528)]),.base (.forbidden [(2,67),(1,132),(3,528)]),.base (.forbidden [(3,67),(0,132),(1,528)]),.base (.forbidden [(3,67),(0,132),(2,528)]),.base (.forbidden [(3,67),(1,132),(0,528)]),.base (.forbidden [(3,67),(1,132),(2,528)]),.base (.forbidden [(3,67),(2,132),(0,528)]),.base (.forbidden [(3,67),(2,132),(1,528)])]
private theorem ok4840 : sourceBatch canon pool i pins db 4840 t4840=true := by decide +kernel
theorem src4848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4848 := sourceExtend h (src4840 h) ok4840
private def t4848 : Array Src := #[.base (.forbidden [(1,67),(0,132),(2,544)]),.base (.forbidden [(1,67),(0,132),(3,544)]),.base (.forbidden [(2,67),(0,132),(1,544)]),.base (.forbidden [(2,67),(0,132),(3,544)]),.base (.forbidden [(2,67),(1,132),(0,544)]),.base (.forbidden [(2,67),(1,132),(3,544)]),.base (.forbidden [(2,67),(3,132),(1,544)]),.base (.forbidden [(3,67),(0,132),(1,544)])]
private theorem ok4848 : sourceBatch canon pool i pins db 4848 t4848=true := by decide +kernel
theorem src4856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4856 := sourceExtend h (src4848 h) ok4848
private def t4856 : Array Src := #[.base (.forbidden [(3,67),(0,132),(2,544)]),.base (.forbidden [(3,67),(1,132),(0,544)]),.base (.forbidden [(3,67),(1,132),(2,544)]),.base (.forbidden [(3,67),(2,132),(0,544)]),.base (.forbidden [(3,67),(2,132),(1,544)]),.base (.forbidden [(0,67),(1,132),(2,768)]),.base (.forbidden [(0,67),(1,132),(3,768)]),.base (.forbidden [(0,67),(2,132),(3,768)])]
private theorem ok4856 : sourceBatch canon pool i pins db 4856 t4856=true := by decide +kernel
theorem src4864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4864 := sourceExtend h (src4856 h) ok4856
end FiveSorted
