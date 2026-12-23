import FiveSortedSrc26

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1728 : Array Src := #[.base (.forbidden [(2,13),(0,258),(1,544)]),.base (.forbidden [(2,13),(3,258),(0,544)]),.base (.forbidden [(2,13),(3,258),(1,544)]),.base (.forbidden [(3,13),(0,258),(1,544)]),.base (.forbidden [(3,13),(0,258),(2,544)]),.base (.forbidden [(3,13),(2,258),(0,544)]),.base (.forbidden [(3,13),(2,258),(1,544)]),.base (.forbidden [(0,13),(1,258),(3,576)])]
private theorem ok1728 : sourceBatch canon pool i pins db 1728 t1728=true := by decide +kernel
theorem src1736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1736 := sourceExtend h (src1728 h) ok1728
private def t1736 : Array Src := #[.base (.forbidden [(0,13),(2,258),(3,576)]),.base (.forbidden [(0,13),(3,258),(1,576)]),.base (.forbidden [(1,13),(0,258),(2,576)]),.base (.forbidden [(1,13),(2,258),(0,576)]),.base (.forbidden [(1,13),(2,258),(3,576)]),.base (.forbidden [(1,13),(3,258),(2,576)]),.base (.forbidden [(2,13),(0,258),(1,576)]),.base (.forbidden [(2,13),(0,258),(3,576)])]
private theorem ok1736 : sourceBatch canon pool i pins db 1736 t1736=true := by decide +kernel
theorem src1744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1744 := sourceExtend h (src1736 h) ok1736
private def t1744 : Array Src := #[.base (.forbidden [(2,13),(3,258),(0,576)]),.base (.forbidden [(2,13),(3,258),(1,576)]),.base (.forbidden [(3,13),(0,258),(1,576)]),.base (.forbidden [(3,13),(0,258),(2,576)]),.base (.forbidden [(3,13),(1,258),(2,576)]),.base (.forbidden [(3,13),(2,258),(1,576)]),.base (.forbidden [(0,13),(1,258),(3,640)]),.base (.forbidden [(0,13),(2,258),(3,640)])]
private theorem ok1744 : sourceBatch canon pool i pins db 1744 t1744=true := by decide +kernel
theorem src1752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1752 := sourceExtend h (src1744 h) ok1744
private def t1752 : Array Src := #[.base (.forbidden [(1,13),(0,258),(3,640)]),.base (.forbidden [(1,13),(2,258),(3,640)]),.base (.forbidden [(2,13),(0,258),(3,640)]),.base (.forbidden [(2,13),(1,258),(3,640)]),.base (.forbidden [(0,13),(1,272),(2,514)]),.base (.forbidden [(0,13),(1,272),(3,514)]),.base (.forbidden [(1,13),(0,272),(3,514)]),.base (.forbidden [(1,13),(2,272),(3,514)])]
private theorem ok1752 : sourceBatch canon pool i pins db 1752 t1752=true := by decide +kernel
theorem src1760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1760 := sourceExtend h (src1752 h) ok1752
private def t1760 : Array Src := #[.base (.forbidden [(1,13),(3,272),(0,514)]),.base (.forbidden [(2,13),(1,272),(3,514)]),.base (.forbidden [(2,13),(3,272),(0,514)]),.base (.forbidden [(2,13),(3,272),(1,514)]),.base (.forbidden [(3,13),(1,272),(2,514)]),.base (.forbidden [(3,13),(2,272),(0,514)]),.base (.forbidden [(0,13),(3,272),(1,544)]),.base (.forbidden [(1,13),(2,272),(0,544)])]
private theorem ok1760 : sourceBatch canon pool i pins db 1760 t1760=true := by decide +kernel
theorem src1768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1768 := sourceExtend h (src1760 h) ok1760
private def t1768 : Array Src := #[.base (.forbidden [(1,13),(2,272),(3,544)]),.base (.forbidden [(1,13),(3,272),(0,544)]),.base (.forbidden [(1,13),(3,272),(2,544)]),.base (.forbidden [(2,13),(1,272),(0,544)]),.base (.forbidden [(2,13),(3,272),(0,544)]),.base (.forbidden [(3,13),(1,272),(2,544)]),.base (.forbidden [(3,13),(2,272),(1,544)]),.base (.forbidden [(0,13),(1,272),(3,576)])]
private theorem ok1768 : sourceBatch canon pool i pins db 1768 t1768=true := by decide +kernel
theorem src1776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1776 := sourceExtend h (src1768 h) ok1768
private def t1776 : Array Src := #[.base (.forbidden [(0,13),(2,272),(3,576)]),.base (.forbidden [(0,13),(3,272),(1,576)]),.base (.forbidden [(0,13),(3,272),(2,576)]),.base (.forbidden [(1,13),(0,272),(2,576)]),.base (.forbidden [(1,13),(0,272),(3,576)]),.base (.forbidden [(1,13),(2,272),(0,576)]),.base (.forbidden [(1,13),(3,272),(0,576)]),.base (.forbidden [(1,13),(3,272),(2,576)])]
private theorem ok1776 : sourceBatch canon pool i pins db 1776 t1776=true := by decide +kernel
theorem src1784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1784 := sourceExtend h (src1776 h) ok1776
private def t1784 : Array Src := #[.base (.forbidden [(2,13),(1,272),(0,576)]),.base (.forbidden [(2,13),(3,272),(0,576)]),.base (.forbidden [(2,13),(3,272),(1,576)]),.base (.forbidden [(3,13),(0,272),(1,576)]),.base (.forbidden [(3,13),(0,272),(2,576)]),.base (.forbidden [(3,13),(1,272),(0,576)]),.base (.forbidden [(3,13),(1,272),(2,576)]),.base (.forbidden [(3,13),(2,272),(0,576)])]
private theorem ok1784 : sourceBatch canon pool i pins db 1784 t1784=true := by decide +kernel
theorem src1792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1792 := sourceExtend h (src1784 h) ok1784
end FiveSorted
