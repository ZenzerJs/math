import FiveSortedSrc70

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4544 : Array Src := #[.base (.forbidden [(0,49),(3,192),(1,768)]),.base (.forbidden [(0,49),(3,192),(2,768)]),.base (.forbidden [(1,49),(2,192),(0,768)]),.base (.forbidden [(1,49),(3,192),(0,768)]),.base (.forbidden [(1,49),(3,192),(2,768)]),.base (.forbidden [(2,49),(1,192),(0,768)]),.base (.forbidden [(2,49),(3,192),(0,768)]),.base (.forbidden [(2,49),(3,192),(1,768)])]
private theorem ok4544 : sourceBatch canon pool i pins db 4544 t4544=true := by decide +kernel
theorem src4552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4552 := sourceExtend h (src4544 h) ok4544
private def t4552 : Array Src := #[.base (.forbidden [(3,49),(1,192),(0,768)]),.base (.forbidden [(3,49),(1,192),(2,768)]),.base (.forbidden [(3,49),(2,192),(0,768)]),.base (.forbidden [(3,49),(2,192),(1,768)]),.base (.forbidden [(0,49),(1,258),(2,516)]),.base (.forbidden [(0,49),(3,258),(1,516)]),.base (.forbidden [(0,49),(3,258),(2,516)]),.base (.forbidden [(1,49),(0,258),(2,516)])]
private theorem ok4552 : sourceBatch canon pool i pins db 4552 t4552=true := by decide +kernel
theorem src4560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4560 := sourceExtend h (src4552 h) ok4552
private def t4560 : Array Src := #[.base (.forbidden [(2,49),(3,258),(0,516)]),.base (.forbidden [(3,49),(0,258),(1,516)]),.base (.forbidden [(3,49),(0,258),(2,516)]),.base (.forbidden [(3,49),(1,258),(0,516)]),.base (.forbidden [(3,49),(1,258),(2,516)]),.base (.forbidden [(3,49),(2,258),(0,516)]),.base (.forbidden [(3,49),(2,258),(1,516)]),.base (.forbidden [(0,49),(1,258),(2,520)])]
private theorem ok4560 : sourceBatch canon pool i pins db 4560 t4560=true := by decide +kernel
theorem src4568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4568 := sourceExtend h (src4560 h) ok4560
private def t4568 : Array Src := #[.base (.forbidden [(0,49),(1,258),(3,520)]),.base (.forbidden [(0,49),(3,258),(2,520)]),.base (.forbidden [(1,49),(0,258),(2,520)]),.base (.forbidden [(1,49),(2,258),(3,520)]),.base (.forbidden [(1,49),(3,258),(0,520)]),.base (.forbidden [(1,49),(3,258),(2,520)]),.base (.forbidden [(2,49),(1,258),(3,520)]),.base (.forbidden [(2,49),(3,258),(1,520)])]
private theorem ok4568 : sourceBatch canon pool i pins db 4568 t4568=true := by decide +kernel
theorem src4576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4576 := sourceExtend h (src4568 h) ok4568
private def t4576 : Array Src := #[.base (.forbidden [(3,49),(0,258),(1,520)]),.base (.forbidden [(3,49),(0,258),(2,520)]),.base (.forbidden [(3,49),(1,258),(0,520)]),.base (.forbidden [(3,49),(1,258),(2,520)]),.base (.forbidden [(3,49),(2,258),(1,520)]),.base (.forbidden [(0,49),(2,258),(3,576)]),.base (.forbidden [(0,49),(3,258),(2,576)]),.base (.forbidden [(1,49),(0,258),(2,576)])]
private theorem ok4576 : sourceBatch canon pool i pins db 4576 t4576=true := by decide +kernel
theorem src4584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4584 := sourceExtend h (src4576 h) ok4576
private def t4584 : Array Src := #[.base (.forbidden [(1,49),(2,258),(3,576)]),.base (.forbidden [(1,49),(3,258),(2,576)]),.base (.forbidden [(2,49),(1,258),(0,576)]),.base (.forbidden [(2,49),(3,258),(0,576)]),.base (.forbidden [(2,49),(3,258),(1,576)]),.base (.forbidden [(3,49),(0,258),(1,576)]),.base (.forbidden [(3,49),(0,258),(2,576)]),.base (.forbidden [(3,49),(1,258),(0,576)])]
private theorem ok4584 : sourceBatch canon pool i pins db 4584 t4584=true := by decide +kernel
theorem src4592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4592 := sourceExtend h (src4584 h) ok4584
private def t4592 : Array Src := #[.base (.forbidden [(3,49),(1,258),(2,576)]),.base (.forbidden [(3,49),(2,258),(0,576)]),.base (.forbidden [(3,49),(2,258),(1,576)]),.base (.forbidden [(0,49),(1,258),(3,640)]),.base (.forbidden [(0,49),(2,258),(3,640)]),.base (.forbidden [(1,49),(0,258),(3,640)]),.base (.forbidden [(1,49),(2,258),(3,640)]),.base (.forbidden [(2,49),(0,258),(3,640)])]
private theorem ok4592 : sourceBatch canon pool i pins db 4592 t4592=true := by decide +kernel
theorem src4600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4600 := sourceExtend h (src4592 h) ok4592
private def t4600 : Array Src := #[.base (.forbidden [(2,49),(1,258),(3,640)]),.base (.forbidden [(0,49),(1,260),(3,514)]),.base (.forbidden [(0,49),(3,260),(2,514)]),.base (.forbidden [(2,49),(1,260),(3,514)]),.base (.forbidden [(2,49),(3,260),(0,514)]),.base (.forbidden [(3,49),(0,260),(1,514)]),.base (.forbidden [(3,49),(0,260),(2,514)]),.base (.forbidden [(3,49),(1,260),(0,514)])]
private theorem ok4600 : sourceBatch canon pool i pins db 4600 t4600=true := by decide +kernel
theorem src4608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4608 := sourceExtend h (src4600 h) ok4600
end FiveSorted
