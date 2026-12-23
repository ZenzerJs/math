import FiveSortedSrc75

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4864 : Array Src := #[.base (.forbidden [(1,67),(0,132),(2,768)]),.base (.forbidden [(1,67),(0,132),(3,768)]),.base (.forbidden [(1,67),(2,132),(0,768)]),.base (.forbidden [(1,67),(2,132),(3,768)]),.base (.forbidden [(2,67),(0,132),(1,768)]),.base (.forbidden [(2,67),(0,132),(3,768)]),.base (.forbidden [(2,67),(1,132),(0,768)]),.base (.forbidden [(2,67),(1,132),(3,768)])]
private theorem ok4864 : sourceBatch canon pool i pins db 4864 t4864=true := by decide +kernel
theorem src4872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4872 := sourceExtend h (src4864 h) ok4864
private def t4872 : Array Src := #[.base (.forbidden [(2,67),(3,132),(0,768)]),.base (.forbidden [(3,67),(0,132),(1,768)]),.base (.forbidden [(3,67),(0,132),(2,768)]),.base (.forbidden [(3,67),(1,132),(0,768)]),.base (.forbidden [(3,67),(1,132),(2,768)]),.base (.forbidden [(3,67),(2,132),(0,768)]),.base (.forbidden [(3,67),(2,132),(1,768)]),.base (.forbidden [(0,67),(1,136),(2,260)])]
private theorem ok4872 : sourceBatch canon pool i pins db 4872 t4872=true := by decide +kernel
theorem src4880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4880 := sourceExtend h (src4872 h) ok4872
private def t4880 : Array Src := #[.base (.forbidden [(0,67),(1,136),(3,260)]),.base (.forbidden [(1,67),(0,136),(2,260)]),.base (.forbidden [(1,67),(0,136),(3,260)]),.base (.forbidden [(1,67),(2,136),(0,260)]),.base (.forbidden [(1,67),(2,136),(3,260)]),.base (.forbidden [(2,67),(0,136),(1,260)]),.base (.forbidden [(2,67),(0,136),(3,260)]),.base (.forbidden [(2,67),(1,136),(0,260)])]
private theorem ok4880 : sourceBatch canon pool i pins db 4880 t4880=true := by decide +kernel
theorem src4888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4888 := sourceExtend h (src4880 h) ok4880
private def t4888 : Array Src := #[.base (.forbidden [(2,67),(1,136),(3,260)]),.base (.forbidden [(2,67),(3,136),(0,260)]),.base (.forbidden [(3,67),(0,136),(1,260)]),.base (.forbidden [(3,67),(1,136),(0,260)]),.base (.forbidden [(3,67),(1,136),(2,260)]),.base (.forbidden [(3,67),(2,136),(0,260)]),.base (.forbidden [(3,67),(2,136),(1,260)]),.base (.forbidden [(0,67),(1,136),(2,272)])]
private theorem ok4888 : sourceBatch canon pool i pins db 4888 t4888=true := by decide +kernel
theorem src4896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4896 := sourceExtend h (src4888 h) ok4888
private def t4896 : Array Src := #[.base (.forbidden [(0,67),(1,136),(3,272)]),.base (.forbidden [(1,67),(0,136),(2,272)]),.base (.forbidden [(1,67),(0,136),(3,272)]),.base (.forbidden [(1,67),(2,136),(0,272)]),.base (.forbidden [(1,67),(2,136),(3,272)]),.base (.forbidden [(2,67),(0,136),(1,272)]),.base (.forbidden [(2,67),(0,136),(3,272)]),.base (.forbidden [(2,67),(1,136),(0,272)])]
private theorem ok4896 : sourceBatch canon pool i pins db 4896 t4896=true := by decide +kernel
theorem src4904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4904 := sourceExtend h (src4896 h) ok4896
private def t4904 : Array Src := #[.base (.forbidden [(2,67),(1,136),(3,272)]),.base (.forbidden [(3,67),(0,136),(1,272)]),.base (.forbidden [(3,67),(1,136),(0,272)]),.base (.forbidden [(3,67),(1,136),(2,272)]),.base (.forbidden [(3,67),(2,136),(0,272)]),.base (.forbidden [(3,67),(2,136),(1,272)]),.base (.forbidden [(0,67),(1,136),(2,288)]),.base (.forbidden [(0,67),(1,136),(3,288)])]
private theorem ok4904 : sourceBatch canon pool i pins db 4904 t4904=true := by decide +kernel
theorem src4912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4912 := sourceExtend h (src4904 h) ok4904
private def t4912 : Array Src := #[.base (.forbidden [(1,67),(0,136),(2,288)]),.base (.forbidden [(1,67),(0,136),(3,288)]),.base (.forbidden [(1,67),(2,136),(0,288)]),.base (.forbidden [(1,67),(2,136),(3,288)]),.base (.forbidden [(2,67),(0,136),(1,288)]),.base (.forbidden [(2,67),(0,136),(3,288)]),.base (.forbidden [(2,67),(1,136),(0,288)]),.base (.forbidden [(2,67),(1,136),(3,288)])]
private theorem ok4912 : sourceBatch canon pool i pins db 4912 t4912=true := by decide +kernel
theorem src4920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4920 := sourceExtend h (src4912 h) ok4912
private def t4920 : Array Src := #[.base (.forbidden [(3,67),(0,136),(1,288)]),.base (.forbidden [(3,67),(0,136),(2,288)]),.base (.forbidden [(3,67),(1,136),(0,288)]),.base (.forbidden [(3,67),(1,136),(2,288)]),.base (.forbidden [(3,67),(2,136),(0,288)]),.base (.forbidden [(3,67),(2,136),(1,288)]),.base (.forbidden [(0,67),(1,136),(2,516)]),.base (.forbidden [(0,67),(1,136),(3,516)])]
private theorem ok4920 : sourceBatch canon pool i pins db 4920 t4920=true := by decide +kernel
theorem src4928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4928 := sourceExtend h (src4920 h) ok4920
end FiveSorted
