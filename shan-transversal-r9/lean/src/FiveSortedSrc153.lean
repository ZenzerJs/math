import FiveSortedSrc152

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9792 : Array Src := #[.base (.forbidden [(3,72),(0,130),(1,272),(2,513)]),.base (.forbidden [(3,72),(1,130),(0,272),(2,513)]),.base (.forbidden [(0,72),(1,144),(2,257),(3,514)]),.base (.forbidden [(0,72),(2,144),(1,257),(3,514)]),.base (.forbidden [(0,72),(2,144),(3,257),(1,514)]),.base (.forbidden [(1,72),(2,144),(0,257),(3,514)]),.base (.forbidden [(1,72),(3,144),(2,257),(0,514)]),.base (.forbidden [(2,72),(1,144),(0,257),(3,514)])]
private theorem ok9792 : sourceBatch canon pool i pins db 9792 t9792=true := by decide +kernel
theorem src9800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9800 := sourceExtend h (src9792 h) ok9792
private def t9800 : Array Src := #[.base (.forbidden [(2,72),(1,144),(3,257),(0,514)]),.base (.forbidden [(3,72),(0,144),(1,257),(2,514)]),.base (.forbidden [(3,72),(1,144),(0,257),(2,514)]),.base (.forbidden [(3,72),(1,144),(2,257),(0,514)]),.base (.forbidden [(3,72),(2,144),(0,257),(1,514)]),.base (.forbidden [(3,72),(2,144),(1,257),(0,514)]),.base (.forbidden [(0,72),(1,144),(3,258),(2,513)]),.base (.forbidden [(0,72),(2,144),(1,258),(3,513)])]
private theorem ok9800 : sourceBatch canon pool i pins db 9800 t9800=true := by decide +kernel
theorem src9808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9808 := sourceExtend h (src9800 h) ok9800
private def t9808 : Array Src := #[.base (.forbidden [(0,72),(2,144),(3,258),(1,513)]),.base (.forbidden [(1,72),(2,144),(0,258),(3,513)]),.base (.forbidden [(1,72),(2,144),(3,258),(0,513)]),.base (.forbidden [(2,72),(0,144),(3,258),(1,513)]),.base (.forbidden [(2,72),(1,144),(0,258),(3,513)]),.base (.forbidden [(2,72),(1,144),(3,258),(0,513)]),.base (.forbidden [(3,72),(1,144),(0,258),(2,513)]),.base (.forbidden [(3,72),(1,144),(2,258),(0,513)])]
private theorem ok9808 : sourceBatch canon pool i pins db 9808 t9808=true := by decide +kernel
theorem src9816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9816 := sourceExtend h (src9808 h) ok9808
private def t9816 : Array Src := #[.base (.forbidden [(3,72),(2,144),(0,258),(1,513)]),.base (.forbidden [(3,72),(2,144),(1,258),(0,513)]),.base (.forbidden [(1,80),(0,129),(2,258),(3,520)]),.base (.forbidden [(1,80),(0,129),(3,258),(2,520)]),.base (.forbidden [(2,80),(0,129),(1,258),(3,520)]),.base (.forbidden [(2,80),(0,129),(3,258),(1,520)]),.base (.forbidden [(3,80),(0,129),(1,258),(2,520)]),.base (.forbidden [(3,80),(0,129),(2,258),(1,520)])]
private theorem ok9816 : sourceBatch canon pool i pins db 9816 t9816=true := by decide +kernel
theorem src9824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9824 := sourceExtend h (src9816 h) ok9816
private def t9824 : Array Src := #[.base (.forbidden [(1,80),(0,129),(2,264),(3,514)]),.base (.forbidden [(2,80),(0,129),(1,264),(3,514)]),.base (.forbidden [(2,80),(0,129),(3,264),(1,514)]),.base (.forbidden [(3,80),(0,129),(1,264),(2,514)]),.base (.forbidden [(3,80),(0,129),(2,264),(1,514)]),.base (.forbidden [(0,80),(1,130),(2,257),(3,520)]),.base (.forbidden [(0,80),(1,130),(3,257),(2,520)]),.base (.forbidden [(1,80),(0,130),(2,257),(3,520)])]
private theorem ok9824 : sourceBatch canon pool i pins db 9824 t9824=true := by decide +kernel
theorem src9832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9832 := sourceExtend h (src9824 h) ok9824
private def t9832 : Array Src := #[.base (.forbidden [(1,80),(0,130),(3,257),(2,520)]),.base (.forbidden [(2,80),(0,130),(3,257),(1,520)]),.base (.forbidden [(2,80),(1,130),(3,257),(0,520)]),.base (.forbidden [(3,80),(0,130),(1,257),(2,520)]),.base (.forbidden [(3,80),(0,130),(2,257),(1,520)]),.base (.forbidden [(3,80),(1,130),(2,257),(0,520)]),.base (.forbidden [(0,80),(1,130),(2,264),(3,513)]),.base (.forbidden [(0,80),(1,130),(3,264),(2,513)])]
private theorem ok9832 : sourceBatch canon pool i pins db 9832 t9832=true := by decide +kernel
theorem src9840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9840 := sourceExtend h (src9832 h) ok9832
private def t9840 : Array Src := #[.base (.forbidden [(1,80),(0,130),(2,264),(3,513)]),.base (.forbidden [(1,80),(0,130),(3,264),(2,513)]),.base (.forbidden [(2,80),(0,130),(3,264),(1,513)]),.base (.forbidden [(2,80),(1,130),(0,264),(3,513)]),.base (.forbidden [(3,80),(0,130),(1,264),(2,513)]),.base (.forbidden [(3,80),(0,130),(2,264),(1,513)]),.base (.forbidden [(3,80),(1,130),(0,264),(2,513)]),.base (.forbidden [(0,80),(1,136),(3,257),(2,514)])]
private theorem ok9840 : sourceBatch canon pool i pins db 9840 t9840=true := by decide +kernel
theorem src9848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9848 := sourceExtend h (src9840 h) ok9840
private def t9848 : Array Src := #[.base (.forbidden [(0,80),(2,136),(1,257),(3,514)]),.base (.forbidden [(1,80),(2,136),(0,257),(3,514)]),.base (.forbidden [(1,80),(2,136),(3,257),(0,514)]),.base (.forbidden [(2,80),(0,136),(1,257),(3,514)]),.base (.forbidden [(2,80),(0,136),(3,257),(1,514)]),.base (.forbidden [(2,80),(1,136),(0,257),(3,514)]),.base (.forbidden [(2,80),(1,136),(3,257),(0,514)]),.base (.forbidden [(3,80),(0,136),(1,257),(2,514)])]
private theorem ok9848 : sourceBatch canon pool i pins db 9848 t9848=true := by decide +kernel
theorem src9856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9856 := sourceExtend h (src9848 h) ok9848
end FiveSorted
