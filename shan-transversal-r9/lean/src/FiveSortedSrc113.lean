import FiveSortedSrc112

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7232 : Array Src := #[.base (.forbidden [(1,132),(3,272),(2,544)]),.base (.forbidden [(2,132),(0,272),(1,544)]),.base (.forbidden [(2,132),(1,272),(0,544)]),.base (.forbidden [(2,132),(1,272),(3,544)]),.base (.forbidden [(2,132),(3,272),(1,544)]),.base (.forbidden [(0,132),(1,272),(2,576)]),.base (.forbidden [(0,132),(1,272),(3,576)]),.base (.forbidden [(0,132),(2,272),(1,576)])]
private theorem ok7232 : sourceBatch canon pool i pins db 7232 t7232=true := by decide +kernel
theorem src7240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7240 := sourceExtend h (src7232 h) ok7232
private def t7240 : Array Src := #[.base (.forbidden [(0,132),(2,272),(3,576)]),.base (.forbidden [(0,132),(3,272),(1,576)]),.base (.forbidden [(0,132),(3,272),(2,576)]),.base (.forbidden [(1,132),(0,272),(2,576)]),.base (.forbidden [(1,132),(0,272),(3,576)]),.base (.forbidden [(1,132),(2,272),(0,576)]),.base (.forbidden [(1,132),(2,272),(3,576)]),.base (.forbidden [(1,132),(3,272),(0,576)])]
private theorem ok7240 : sourceBatch canon pool i pins db 7240 t7240=true := by decide +kernel
theorem src7248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7248 := sourceExtend h (src7240 h) ok7240
private def t7248 : Array Src := #[.base (.forbidden [(1,132),(3,272),(2,576)]),.base (.forbidden [(2,132),(0,272),(1,576)]),.base (.forbidden [(2,132),(0,272),(3,576)]),.base (.forbidden [(2,132),(1,272),(0,576)]),.base (.forbidden [(2,132),(1,272),(3,576)]),.base (.forbidden [(2,132),(3,272),(0,576)]),.base (.forbidden [(2,132),(3,272),(1,576)]),.base (.forbidden [(3,132),(0,272),(1,576)])]
private theorem ok7248 : sourceBatch canon pool i pins db 7248 t7248=true := by decide +kernel
theorem src7256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7256 := sourceExtend h (src7248 h) ok7248
private def t7256 : Array Src := #[.base (.forbidden [(3,132),(2,272),(0,576)]),.base (.forbidden [(0,132),(1,288),(2,520)]),.base (.forbidden [(0,132),(1,288),(3,520)]),.base (.forbidden [(0,132),(2,288),(1,520)]),.base (.forbidden [(0,132),(2,288),(3,520)]),.base (.forbidden [(0,132),(3,288),(1,520)]),.base (.forbidden [(0,132),(3,288),(2,520)]),.base (.forbidden [(1,132),(0,288),(2,520)])]
private theorem ok7256 : sourceBatch canon pool i pins db 7256 t7256=true := by decide +kernel
theorem src7264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7264 := sourceExtend h (src7256 h) ok7256
private def t7264 : Array Src := #[.base (.forbidden [(1,132),(0,288),(3,520)]),.base (.forbidden [(1,132),(2,288),(0,520)]),.base (.forbidden [(1,132),(2,288),(3,520)]),.base (.forbidden [(1,132),(3,288),(0,520)]),.base (.forbidden [(1,132),(3,288),(2,520)]),.base (.forbidden [(2,132),(0,288),(1,520)]),.base (.forbidden [(2,132),(0,288),(3,520)]),.base (.forbidden [(2,132),(1,288),(0,520)])]
private theorem ok7264 : sourceBatch canon pool i pins db 7264 t7264=true := by decide +kernel
theorem src7272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7272 := sourceExtend h (src7264 h) ok7264
private def t7272 : Array Src := #[.base (.forbidden [(2,132),(1,288),(3,520)]),.base (.forbidden [(2,132),(3,288),(0,520)]),.base (.forbidden [(2,132),(3,288),(1,520)]),.base (.forbidden [(0,132),(1,288),(2,528)]),.base (.forbidden [(0,132),(1,288),(3,528)]),.base (.forbidden [(0,132),(2,288),(1,528)]),.base (.forbidden [(0,132),(2,288),(3,528)]),.base (.forbidden [(0,132),(3,288),(1,528)])]
private theorem ok7272 : sourceBatch canon pool i pins db 7272 t7272=true := by decide +kernel
theorem src7280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7280 := sourceExtend h (src7272 h) ok7272
private def t7280 : Array Src := #[.base (.forbidden [(0,132),(3,288),(2,528)]),.base (.forbidden [(1,132),(0,288),(2,528)]),.base (.forbidden [(1,132),(0,288),(3,528)]),.base (.forbidden [(1,132),(2,288),(0,528)]),.base (.forbidden [(1,132),(2,288),(3,528)]),.base (.forbidden [(1,132),(3,288),(0,528)]),.base (.forbidden [(1,132),(3,288),(2,528)]),.base (.forbidden [(2,132),(0,288),(1,528)])]
private theorem ok7280 : sourceBatch canon pool i pins db 7280 t7280=true := by decide +kernel
theorem src7288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7288 := sourceExtend h (src7280 h) ok7280
private def t7288 : Array Src := #[.base (.forbidden [(2,132),(0,288),(3,528)]),.base (.forbidden [(2,132),(1,288),(0,528)]),.base (.forbidden [(2,132),(1,288),(3,528)]),.base (.forbidden [(2,132),(3,288),(1,528)]),.base (.forbidden [(3,132),(1,288),(2,528)]),.base (.forbidden [(0,132),(1,320),(2,513)]),.base (.forbidden [(0,132),(1,320),(3,513)]),.base (.forbidden [(0,132),(2,320),(1,513)])]
private theorem ok7288 : sourceBatch canon pool i pins db 7288 t7288=true := by decide +kernel
theorem src7296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7296 := sourceExtend h (src7288 h) ok7288
end FiveSorted
