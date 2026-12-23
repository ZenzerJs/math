import FiveSortedSrc89

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5760 : Array Src := #[.base (.forbidden [(2,68),(1,272),(3,513)]),.base (.forbidden [(2,68),(3,272),(0,513)]),.base (.forbidden [(2,68),(3,272),(1,513)]),.base (.forbidden [(3,68),(0,272),(1,513)]),.base (.forbidden [(3,68),(0,272),(2,513)]),.base (.forbidden [(3,68),(1,272),(0,513)]),.base (.forbidden [(3,68),(1,272),(2,513)]),.base (.forbidden [(3,68),(2,272),(0,513)])]
private theorem ok5760 : sourceBatch canon pool i pins db 5760 t5760=true := by decide +kernel
theorem src5768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5768 := sourceExtend h (src5760 h) ok5760
private def t5768 : Array Src := #[.base (.forbidden [(3,68),(2,272),(1,513)]),.base (.forbidden [(0,68),(1,272),(3,640)]),.base (.forbidden [(0,68),(2,272),(3,640)]),.base (.forbidden [(1,68),(0,272),(3,640)]),.base (.forbidden [(1,68),(2,272),(3,640)]),.base (.forbidden [(2,68),(0,272),(3,640)]),.base (.forbidden [(2,68),(1,272),(3,640)]),.base (.forbidden [(3,68),(2,272),(1,640)])]
private theorem ok5768 : sourceBatch canon pool i pins db 5768 t5768=true := by decide +kernel
theorem src5776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5776 := sourceExtend h (src5768 h) ok5768
private def t5776 : Array Src := #[.base (.forbidden [(0,68),(2,384),(1,513)]),.base (.forbidden [(0,68),(3,384),(1,513)]),.base (.forbidden [(0,68),(3,384),(2,513)]),.base (.forbidden [(1,68),(2,384),(0,513)]),.base (.forbidden [(1,68),(3,384),(0,513)]),.base (.forbidden [(1,68),(3,384),(2,513)]),.base (.forbidden [(2,68),(3,384),(0,513)]),.base (.forbidden [(2,68),(3,384),(1,513)])]
private theorem ok5776 : sourceBatch canon pool i pins db 5776 t5776=true := by decide +kernel
theorem src5784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5784 := sourceExtend h (src5776 h) ok5776
private def t5784 : Array Src := #[.base (.forbidden [(3,68),(2,384),(0,513)]),.base (.forbidden [(3,68),(2,384),(1,513)]),.base (.forbidden [(0,68),(2,384),(1,514)]),.base (.forbidden [(0,68),(2,384),(3,514)]),.base (.forbidden [(0,68),(3,384),(1,514)]),.base (.forbidden [(0,68),(3,384),(2,514)]),.base (.forbidden [(1,68),(2,384),(0,514)]),.base (.forbidden [(1,68),(3,384),(0,514)])]
private theorem ok5784 : sourceBatch canon pool i pins db 5784 t5784=true := by decide +kernel
theorem src5792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5792 := sourceExtend h (src5784 h) ok5784
private def t5792 : Array Src := #[.base (.forbidden [(1,68),(3,384),(2,514)]),.base (.forbidden [(2,68),(3,384),(0,514)]),.base (.forbidden [(2,68),(3,384),(1,514)]),.base (.forbidden [(3,68),(2,384),(0,514)]),.base (.forbidden [(3,68),(2,384),(1,514)]),.base (.forbidden [(0,68),(2,384),(1,520)]),.base (.forbidden [(0,68),(3,384),(1,520)]),.base (.forbidden [(0,68),(3,384),(2,520)])]
private theorem ok5792 : sourceBatch canon pool i pins db 5792 t5792=true := by decide +kernel
theorem src5800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5800 := sourceExtend h (src5792 h) ok5792
private def t5800 : Array Src := #[.base (.forbidden [(1,68),(2,384),(0,520)]),.base (.forbidden [(1,68),(3,384),(0,520)]),.base (.forbidden [(1,68),(3,384),(2,520)]),.base (.forbidden [(2,68),(3,384),(0,520)]),.base (.forbidden [(2,68),(3,384),(1,520)]),.base (.forbidden [(3,68),(2,384),(0,520)]),.base (.forbidden [(3,68),(2,384),(1,520)]),.base (.forbidden [(0,68),(2,384),(1,528)])]
private theorem ok5800 : sourceBatch canon pool i pins db 5800 t5800=true := by decide +kernel
theorem src5808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5808 := sourceExtend h (src5800 h) ok5800
private def t5808 : Array Src := #[.base (.forbidden [(0,68),(3,384),(1,528)]),.base (.forbidden [(0,68),(3,384),(2,528)]),.base (.forbidden [(1,68),(2,384),(0,528)]),.base (.forbidden [(1,68),(3,384),(0,528)]),.base (.forbidden [(1,68),(3,384),(2,528)]),.base (.forbidden [(2,68),(3,384),(0,528)]),.base (.forbidden [(2,68),(3,384),(1,528)]),.base (.forbidden [(3,68),(2,384),(0,528)])]
private theorem ok5808 : sourceBatch canon pool i pins db 5808 t5808=true := by decide +kernel
theorem src5816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5816 := sourceExtend h (src5808 h) ok5808
private def t5816 : Array Src := #[.base (.forbidden [(3,68),(2,384),(1,528)]),.base (.forbidden [(1,72),(0,129),(2,288)]),.base (.forbidden [(1,72),(0,129),(3,288)]),.base (.forbidden [(2,72),(0,129),(1,288)]),.base (.forbidden [(2,72),(0,129),(3,288)]),.base (.forbidden [(3,72),(0,129),(1,288)]),.base (.forbidden [(3,72),(0,129),(2,288)]),.base (.forbidden [(1,72),(0,129),(2,544)])]
private theorem ok5816 : sourceBatch canon pool i pins db 5816 t5816=true := by decide +kernel
theorem src5824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5824 := sourceExtend h (src5816 h) ok5816
end FiveSorted
