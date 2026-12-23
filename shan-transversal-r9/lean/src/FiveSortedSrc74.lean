import FiveSortedSrc73

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4736 : Array Src := #[.base (.forbidden [(3,49),(2,320),(0,520)]),.base (.forbidden [(3,49),(2,320),(1,520)]),.base (.forbidden [(0,49),(1,320),(3,640)]),.base (.forbidden [(0,49),(2,320),(3,640)]),.base (.forbidden [(1,49),(0,320),(3,640)]),.base (.forbidden [(1,49),(2,320),(3,640)]),.base (.forbidden [(2,49),(0,320),(3,640)]),.base (.forbidden [(2,49),(1,320),(3,640)])]
private theorem ok4736 : sourceBatch canon pool i pins db 4736 t4736=true := by decide +kernel
theorem src4744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4744 := sourceExtend h (src4736 h) ok4736
private def t4744 : Array Src := #[.base (.forbidden [(0,49),(2,384),(1,514)]),.base (.forbidden [(0,49),(3,384),(1,514)]),.base (.forbidden [(0,49),(3,384),(2,514)]),.base (.forbidden [(1,49),(2,384),(0,514)]),.base (.forbidden [(1,49),(3,384),(0,514)]),.base (.forbidden [(1,49),(3,384),(2,514)]),.base (.forbidden [(2,49),(3,384),(0,514)]),.base (.forbidden [(2,49),(3,384),(1,514)])]
private theorem ok4744 : sourceBatch canon pool i pins db 4744 t4744=true := by decide +kernel
theorem src4752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4752 := sourceExtend h (src4744 h) ok4744
private def t4752 : Array Src := #[.base (.forbidden [(3,49),(2,384),(0,514)]),.base (.forbidden [(3,49),(2,384),(1,514)]),.base (.forbidden [(0,49),(2,384),(1,516)]),.base (.forbidden [(0,49),(3,384),(1,516)]),.base (.forbidden [(0,49),(3,384),(2,516)]),.base (.forbidden [(1,49),(2,384),(0,516)]),.base (.forbidden [(1,49),(3,384),(0,516)]),.base (.forbidden [(1,49),(3,384),(2,516)])]
private theorem ok4752 : sourceBatch canon pool i pins db 4752 t4752=true := by decide +kernel
theorem src4760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4760 := sourceExtend h (src4752 h) ok4752
private def t4760 : Array Src := #[.base (.forbidden [(2,49),(3,384),(0,516)]),.base (.forbidden [(2,49),(3,384),(1,516)]),.base (.forbidden [(3,49),(2,384),(0,516)]),.base (.forbidden [(3,49),(2,384),(1,516)]),.base (.forbidden [(0,49),(2,384),(1,520)]),.base (.forbidden [(0,49),(3,384),(1,520)]),.base (.forbidden [(0,49),(3,384),(2,520)]),.base (.forbidden [(1,49),(2,384),(0,520)])]
private theorem ok4760 : sourceBatch canon pool i pins db 4760 t4760=true := by decide +kernel
theorem src4768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4768 := sourceExtend h (src4760 h) ok4760
private def t4768 : Array Src := #[.base (.forbidden [(1,49),(3,384),(0,520)]),.base (.forbidden [(1,49),(3,384),(2,520)]),.base (.forbidden [(2,49),(3,384),(0,520)]),.base (.forbidden [(2,49),(3,384),(1,520)]),.base (.forbidden [(3,49),(2,384),(0,520)]),.base (.forbidden [(3,49),(2,384),(1,520)]),.base (.forbidden [(0,49),(2,384),(1,576)]),.base (.forbidden [(0,49),(3,384),(1,576)])]
private theorem ok4768 : sourceBatch canon pool i pins db 4768 t4768=true := by decide +kernel
theorem src4776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4776 := sourceExtend h (src4768 h) ok4768
private def t4776 : Array Src := #[.base (.forbidden [(0,49),(3,384),(2,576)]),.base (.forbidden [(1,49),(2,384),(0,576)]),.base (.forbidden [(1,49),(3,384),(0,576)]),.base (.forbidden [(1,49),(3,384),(2,576)]),.base (.forbidden [(2,49),(3,384),(0,576)]),.base (.forbidden [(2,49),(3,384),(1,576)]),.base (.forbidden [(3,49),(2,384),(0,576)]),.base (.forbidden [(3,49),(2,384),(1,576)])]
private theorem ok4776 : sourceBatch canon pool i pins db 4776 t4776=true := by decide +kernel
theorem src4784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4784 := sourceExtend h (src4776 h) ok4776
private def t4784 : Array Src := #[.base (.forbidden [(1,67),(0,132),(2,264)]),.base (.forbidden [(1,67),(0,132),(3,264)]),.base (.forbidden [(2,67),(0,132),(1,264)]),.base (.forbidden [(2,67),(0,132),(3,264)]),.base (.forbidden [(2,67),(1,132),(0,264)]),.base (.forbidden [(2,67),(1,132),(3,264)]),.base (.forbidden [(3,67),(0,132),(1,264)]),.base (.forbidden [(3,67),(0,132),(2,264)])]
private theorem ok4784 : sourceBatch canon pool i pins db 4784 t4784=true := by decide +kernel
theorem src4792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4792 := sourceExtend h (src4784 h) ok4784
private def t4792 : Array Src := #[.base (.forbidden [(3,67),(1,132),(0,264)]),.base (.forbidden [(3,67),(1,132),(2,264)]),.base (.forbidden [(3,67),(2,132),(0,264)]),.base (.forbidden [(3,67),(2,132),(1,264)]),.base (.forbidden [(1,67),(0,132),(2,272)]),.base (.forbidden [(1,67),(0,132),(3,272)]),.base (.forbidden [(2,67),(0,132),(1,272)]),.base (.forbidden [(2,67),(0,132),(3,272)])]
private theorem ok4792 : sourceBatch canon pool i pins db 4792 t4792=true := by decide +kernel
theorem src4800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4800 := sourceExtend h (src4792 h) ok4792
end FiveSorted
