import FiveSortedSrc25

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1664 : Array Src := #[.base (.forbidden [(2,13),(1,192),(0,514)]),.base (.forbidden [(2,13),(3,192),(0,514)]),.base (.forbidden [(2,13),(3,192),(1,514)]),.base (.forbidden [(3,13),(1,192),(0,514)]),.base (.forbidden [(3,13),(1,192),(2,514)]),.base (.forbidden [(3,13),(2,192),(0,514)]),.base (.forbidden [(3,13),(2,192),(1,514)]),.base (.forbidden [(0,13),(1,192),(2,528)])]
private theorem ok1664 : sourceBatch canon pool i pins db 1664 t1664=true := by decide +kernel
theorem src1672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1672 := sourceExtend h (src1664 h) ok1664
private def t1672 : Array Src := #[.base (.forbidden [(0,13),(2,192),(1,528)]),.base (.forbidden [(0,13),(2,192),(3,528)]),.base (.forbidden [(0,13),(3,192),(1,528)]),.base (.forbidden [(0,13),(3,192),(2,528)]),.base (.forbidden [(1,13),(2,192),(0,528)]),.base (.forbidden [(1,13),(2,192),(3,528)]),.base (.forbidden [(1,13),(3,192),(0,528)]),.base (.forbidden [(1,13),(3,192),(2,528)])]
private theorem ok1672 : sourceBatch canon pool i pins db 1672 t1672=true := by decide +kernel
theorem src1680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1680 := sourceExtend h (src1672 h) ok1672
private def t1680 : Array Src := #[.base (.forbidden [(2,13),(1,192),(0,528)]),.base (.forbidden [(2,13),(3,192),(0,528)]),.base (.forbidden [(2,13),(3,192),(1,528)]),.base (.forbidden [(3,13),(1,192),(2,528)]),.base (.forbidden [(3,13),(2,192),(0,528)]),.base (.forbidden [(3,13),(2,192),(1,528)]),.base (.forbidden [(0,13),(1,192),(2,544)]),.base (.forbidden [(0,13),(2,192),(1,544)])]
private theorem ok1680 : sourceBatch canon pool i pins db 1680 t1680=true := by decide +kernel
theorem src1688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1688 := sourceExtend h (src1680 h) ok1680
private def t1688 : Array Src := #[.base (.forbidden [(0,13),(2,192),(3,544)]),.base (.forbidden [(0,13),(3,192),(1,544)]),.base (.forbidden [(0,13),(3,192),(2,544)]),.base (.forbidden [(1,13),(2,192),(0,544)]),.base (.forbidden [(1,13),(2,192),(3,544)]),.base (.forbidden [(1,13),(3,192),(0,544)]),.base (.forbidden [(1,13),(3,192),(2,544)]),.base (.forbidden [(2,13),(1,192),(0,544)])]
private theorem ok1688 : sourceBatch canon pool i pins db 1688 t1688=true := by decide +kernel
theorem src1696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1696 := sourceExtend h (src1688 h) ok1688
private def t1696 : Array Src := #[.base (.forbidden [(2,13),(3,192),(0,544)]),.base (.forbidden [(2,13),(3,192),(1,544)]),.base (.forbidden [(3,13),(1,192),(0,544)]),.base (.forbidden [(3,13),(1,192),(2,544)]),.base (.forbidden [(3,13),(2,192),(0,544)]),.base (.forbidden [(3,13),(2,192),(1,544)]),.base (.forbidden [(0,13),(2,192),(1,768)]),.base (.forbidden [(0,13),(3,192),(1,768)])]
private theorem ok1696 : sourceBatch canon pool i pins db 1696 t1696=true := by decide +kernel
theorem src1704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1704 := sourceExtend h (src1696 h) ok1696
private def t1704 : Array Src := #[.base (.forbidden [(0,13),(3,192),(2,768)]),.base (.forbidden [(1,13),(2,192),(0,768)]),.base (.forbidden [(1,13),(3,192),(0,768)]),.base (.forbidden [(1,13),(3,192),(2,768)]),.base (.forbidden [(2,13),(1,192),(0,768)]),.base (.forbidden [(2,13),(3,192),(0,768)]),.base (.forbidden [(2,13),(3,192),(1,768)]),.base (.forbidden [(3,13),(1,192),(0,768)])]
private theorem ok1704 : sourceBatch canon pool i pins db 1704 t1704=true := by decide +kernel
theorem src1712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1712 := sourceExtend h (src1704 h) ok1704
private def t1712 : Array Src := #[.base (.forbidden [(3,13),(2,192),(0,768)]),.base (.forbidden [(3,13),(2,192),(1,768)]),.base (.forbidden [(0,13),(3,258),(2,528)]),.base (.forbidden [(1,13),(0,258),(2,528)]),.base (.forbidden [(1,13),(0,258),(3,528)]),.base (.forbidden [(1,13),(2,258),(3,528)]),.base (.forbidden [(1,13),(3,258),(0,528)]),.base (.forbidden [(1,13),(3,258),(2,528)])]
private theorem ok1712 : sourceBatch canon pool i pins db 1712 t1712=true := by decide +kernel
theorem src1720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1720 := sourceExtend h (src1712 h) ok1712
private def t1720 : Array Src := #[.base (.forbidden [(2,13),(0,258),(3,528)]),.base (.forbidden [(2,13),(3,258),(0,528)]),.base (.forbidden [(3,13),(1,258),(2,528)]),.base (.forbidden [(0,13),(1,258),(2,544)]),.base (.forbidden [(0,13),(3,258),(1,544)]),.base (.forbidden [(1,13),(0,258),(3,544)]),.base (.forbidden [(1,13),(3,258),(0,544)]),.base (.forbidden [(1,13),(3,258),(2,544)])]
private theorem ok1720 : sourceBatch canon pool i pins db 1720 t1720=true := by decide +kernel
theorem src1728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1728 := sourceExtend h (src1720 h) ok1720
end FiveSorted
