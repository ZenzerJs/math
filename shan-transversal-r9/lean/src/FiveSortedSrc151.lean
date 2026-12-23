import FiveSortedSrc150

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9664 : Array Src := #[.base (.forbidden [(2,36),(0,144),(1,257),(3,514)]),.base (.forbidden [(2,36),(1,144),(0,257),(3,514)]),.base (.forbidden [(2,36),(1,144),(3,257),(0,514)]),.base (.forbidden [(3,36),(1,144),(2,257),(0,514)]),.base (.forbidden [(3,36),(2,144),(0,257),(1,514)]),.base (.forbidden [(3,36),(2,144),(1,257),(0,514)]),.base (.forbidden [(0,36),(1,144),(2,258),(3,513)]),.base (.forbidden [(0,36),(1,144),(3,258),(2,513)])]
private theorem ok9664 : sourceBatch canon pool i pins db 9664 t9664=true := by decide +kernel
theorem src9672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9672 := sourceExtend h (src9664 h) ok9664
private def t9672 : Array Src := #[.base (.forbidden [(0,36),(2,144),(1,258),(3,513)]),.base (.forbidden [(0,36),(2,144),(3,258),(1,513)]),.base (.forbidden [(1,36),(2,144),(0,258),(3,513)]),.base (.forbidden [(1,36),(2,144),(3,258),(0,513)]),.base (.forbidden [(2,36),(0,144),(3,258),(1,513)]),.base (.forbidden [(2,36),(1,144),(0,258),(3,513)]),.base (.forbidden [(2,36),(1,144),(3,258),(0,513)]),.base (.forbidden [(2,36),(3,144),(0,258),(1,513)])]
private theorem ok9672 : sourceBatch canon pool i pins db 9672 t9672=true := by decide +kernel
theorem src9680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9680 := sourceExtend h (src9672 h) ok9672
private def t9680 : Array Src := #[.base (.forbidden [(3,36),(1,144),(0,258),(2,513)]),.base (.forbidden [(3,36),(1,144),(2,258),(0,513)]),.base (.forbidden [(3,36),(2,144),(0,258),(1,513)]),.base (.forbidden [(3,36),(2,144),(1,258),(0,513)]),.base (.forbidden [(0,36),(2,192),(1,257),(3,514)]),.base (.forbidden [(0,36),(2,192),(3,257),(1,514)]),.base (.forbidden [(0,36),(3,192),(1,257),(2,514)]),.base (.forbidden [(0,36),(3,192),(2,257),(1,514)])]
private theorem ok9680 : sourceBatch canon pool i pins db 9680 t9680=true := by decide +kernel
theorem src9688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9688 := sourceExtend h (src9680 h) ok9680
private def t9688 : Array Src := #[.base (.forbidden [(1,36),(2,192),(0,257),(3,514)]),.base (.forbidden [(1,36),(2,192),(3,257),(0,514)]),.base (.forbidden [(1,36),(3,192),(0,257),(2,514)]),.base (.forbidden [(1,36),(3,192),(2,257),(0,514)]),.base (.forbidden [(2,36),(1,192),(3,257),(0,514)]),.base (.forbidden [(2,36),(3,192),(0,257),(1,514)]),.base (.forbidden [(2,36),(3,192),(1,257),(0,514)]),.base (.forbidden [(3,36),(2,192),(0,257),(1,514)])]
private theorem ok9688 : sourceBatch canon pool i pins db 9688 t9688=true := by decide +kernel
theorem src9696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9696 := sourceExtend h (src9688 h) ok9688
private def t9696 : Array Src := #[.base (.forbidden [(3,36),(2,192),(1,257),(0,514)]),.base (.forbidden [(0,36),(1,192),(3,258),(2,513)]),.base (.forbidden [(0,36),(2,192),(1,258),(3,513)]),.base (.forbidden [(0,36),(2,192),(3,258),(1,513)]),.base (.forbidden [(0,36),(3,192),(1,258),(2,513)]),.base (.forbidden [(0,36),(3,192),(2,258),(1,513)]),.base (.forbidden [(1,36),(2,192),(0,258),(3,513)]),.base (.forbidden [(1,36),(2,192),(3,258),(0,513)])]
private theorem ok9696 : sourceBatch canon pool i pins db 9696 t9696=true := by decide +kernel
theorem src9704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9704 := sourceExtend h (src9696 h) ok9696
private def t9704 : Array Src := #[.base (.forbidden [(1,36),(3,192),(0,258),(2,513)]),.base (.forbidden [(1,36),(3,192),(2,258),(0,513)]),.base (.forbidden [(2,36),(1,192),(3,258),(0,513)]),.base (.forbidden [(2,36),(3,192),(0,258),(1,513)]),.base (.forbidden [(3,36),(1,192),(0,258),(2,513)]),.base (.forbidden [(3,36),(2,192),(0,258),(1,513)]),.base (.forbidden [(3,36),(2,192),(1,258),(0,513)]),.base (.forbidden [(1,68),(0,129),(2,258),(3,544)])]
private theorem ok9704 : sourceBatch canon pool i pins db 9704 t9704=true := by decide +kernel
theorem src9712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9712 := sourceExtend h (src9704 h) ok9704
private def t9712 : Array Src := #[.base (.forbidden [(1,68),(0,129),(3,258),(2,544)]),.base (.forbidden [(2,68),(0,129),(1,258),(3,544)]),.base (.forbidden [(2,68),(0,129),(3,258),(1,544)]),.base (.forbidden [(3,68),(0,129),(1,258),(2,544)]),.base (.forbidden [(3,68),(0,129),(2,258),(1,544)]),.base (.forbidden [(1,68),(0,129),(2,288),(3,514)]),.base (.forbidden [(1,68),(0,129),(3,288),(2,514)]),.base (.forbidden [(2,68),(0,129),(1,288),(3,514)])]
private theorem ok9712 : sourceBatch canon pool i pins db 9712 t9712=true := by decide +kernel
theorem src9720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9720 := sourceExtend h (src9712 h) ok9712
private def t9720 : Array Src := #[.base (.forbidden [(2,68),(0,129),(3,288),(1,514)]),.base (.forbidden [(3,68),(0,129),(1,288),(2,514)]),.base (.forbidden [(3,68),(0,129),(2,288),(1,514)]),.base (.forbidden [(0,68),(1,130),(2,257),(3,544)]),.base (.forbidden [(0,68),(1,130),(3,257),(2,544)]),.base (.forbidden [(1,68),(0,130),(2,257),(3,544)]),.base (.forbidden [(2,68),(0,130),(1,257),(3,544)]),.base (.forbidden [(2,68),(0,130),(3,257),(1,544)])]
private theorem ok9720 : sourceBatch canon pool i pins db 9720 t9720=true := by decide +kernel
theorem src9728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9728 := sourceExtend h (src9720 h) ok9720
end FiveSorted
