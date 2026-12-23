import FiveSortedSrc148

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9536 : Array Src := #[.base (.forbidden [(3,36),(1,80),(0,258),(2,520)]),.base (.forbidden [(0,36),(1,80),(2,264),(3,513)]),.base (.forbidden [(0,36),(3,80),(2,264),(1,513)]),.base (.forbidden [(1,36),(0,80),(2,264),(3,513)]),.base (.forbidden [(1,36),(3,80),(2,264),(0,513)]),.base (.forbidden [(2,36),(1,80),(0,264),(3,513)]),.base (.forbidden [(3,36),(0,80),(1,264),(2,513)]),.base (.forbidden [(3,36),(1,80),(2,264),(0,513)])]
private theorem ok9536 : sourceBatch canon pool i pins db 9536 t9536=true := by decide +kernel
theorem src9544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9544 := sourceExtend h (src9536 h) ok9536
private def t9544 : Array Src := #[.base (.forbidden [(3,36),(2,80),(0,264),(1,513)]),.base (.forbidden [(3,36),(2,80),(1,264),(0,513)]),.base (.forbidden [(0,36),(1,80),(3,264),(2,514)]),.base (.forbidden [(0,36),(2,80),(3,264),(1,514)]),.base (.forbidden [(1,36),(0,80),(3,264),(2,514)]),.base (.forbidden [(1,36),(2,80),(3,264),(0,514)]),.base (.forbidden [(2,36),(1,80),(0,264),(3,514)]),.base (.forbidden [(3,36),(0,80),(2,264),(1,514)])]
private theorem ok9544 : sourceBatch canon pool i pins db 9544 t9544=true := by decide +kernel
theorem src9552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9552 := sourceExtend h (src9544 h) ok9544
private def t9552 : Array Src := #[.base (.forbidden [(3,36),(1,80),(2,264),(0,514)]),.base (.forbidden [(3,36),(2,80),(1,264),(0,514)]),.base (.forbidden [(1,36),(0,129),(2,258),(3,520)]),.base (.forbidden [(1,36),(0,129),(3,258),(2,520)]),.base (.forbidden [(2,36),(0,129),(1,258),(3,520)]),.base (.forbidden [(2,36),(0,129),(3,258),(1,520)]),.base (.forbidden [(3,36),(0,129),(1,258),(2,520)]),.base (.forbidden [(1,36),(0,129),(2,258),(3,528)])]
private theorem ok9552 : sourceBatch canon pool i pins db 9552 t9552=true := by decide +kernel
theorem src9560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9560 := sourceExtend h (src9552 h) ok9552
private def t9560 : Array Src := #[.base (.forbidden [(1,36),(0,129),(3,258),(2,528)]),.base (.forbidden [(2,36),(0,129),(3,258),(1,528)]),.base (.forbidden [(3,36),(0,129),(1,258),(2,528)]),.base (.forbidden [(3,36),(0,129),(2,258),(1,528)]),.base (.forbidden [(1,36),(0,129),(2,258),(3,576)]),.base (.forbidden [(1,36),(0,129),(3,258),(2,576)]),.base (.forbidden [(2,36),(0,129),(1,258),(3,576)]),.base (.forbidden [(2,36),(0,129),(3,258),(1,576)])]
private theorem ok9560 : sourceBatch canon pool i pins db 9560 t9560=true := by decide +kernel
theorem src9568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9568 := sourceExtend h (src9560 h) ok9560
private def t9568 : Array Src := #[.base (.forbidden [(3,36),(0,129),(1,258),(2,576)]),.base (.forbidden [(3,36),(0,129),(2,258),(1,576)]),.base (.forbidden [(1,36),(0,129),(2,264),(3,514)]),.base (.forbidden [(1,36),(0,129),(3,264),(2,514)]),.base (.forbidden [(2,36),(0,129),(1,264),(3,514)]),.base (.forbidden [(2,36),(0,129),(3,264),(1,514)]),.base (.forbidden [(3,36),(0,129),(1,264),(2,514)]),.base (.forbidden [(3,36),(0,129),(2,264),(1,514)])]
private theorem ok9568 : sourceBatch canon pool i pins db 9568 t9568=true := by decide +kernel
theorem src9576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9576 := sourceExtend h (src9568 h) ok9568
private def t9576 : Array Src := #[.base (.forbidden [(1,36),(0,129),(2,272),(3,514)]),.base (.forbidden [(1,36),(0,129),(3,272),(2,514)]),.base (.forbidden [(2,36),(0,129),(1,272),(3,514)]),.base (.forbidden [(2,36),(0,129),(3,272),(1,514)]),.base (.forbidden [(3,36),(0,129),(1,272),(2,514)]),.base (.forbidden [(3,36),(0,129),(2,272),(1,514)]),.base (.forbidden [(1,36),(0,129),(2,320),(3,514)]),.base (.forbidden [(1,36),(0,129),(3,320),(2,514)])]
private theorem ok9576 : sourceBatch canon pool i pins db 9576 t9576=true := by decide +kernel
theorem src9584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9584 := sourceExtend h (src9576 h) ok9576
private def t9584 : Array Src := #[.base (.forbidden [(2,36),(0,129),(1,320),(3,514)]),.base (.forbidden [(2,36),(0,129),(3,320),(1,514)]),.base (.forbidden [(3,36),(0,129),(1,320),(2,514)]),.base (.forbidden [(3,36),(0,129),(2,320),(1,514)]),.base (.forbidden [(0,36),(1,130),(2,257),(3,520)]),.base (.forbidden [(0,36),(1,130),(3,257),(2,520)]),.base (.forbidden [(1,36),(0,130),(2,257),(3,520)]),.base (.forbidden [(1,36),(0,130),(3,257),(2,520)])]
private theorem ok9584 : sourceBatch canon pool i pins db 9584 t9584=true := by decide +kernel
theorem src9592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9592 := sourceExtend h (src9584 h) ok9584
private def t9592 : Array Src := #[.base (.forbidden [(2,36),(0,130),(1,257),(3,520)]),.base (.forbidden [(2,36),(0,130),(3,257),(1,520)]),.base (.forbidden [(2,36),(1,130),(3,257),(0,520)]),.base (.forbidden [(3,36),(0,130),(1,257),(2,520)]),.base (.forbidden [(3,36),(1,130),(2,257),(0,520)]),.base (.forbidden [(0,36),(1,130),(2,257),(3,528)]),.base (.forbidden [(0,36),(1,130),(3,257),(2,528)]),.base (.forbidden [(1,36),(0,130),(2,257),(3,528)])]
private theorem ok9592 : sourceBatch canon pool i pins db 9592 t9592=true := by decide +kernel
theorem src9600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9600 := sourceExtend h (src9592 h) ok9592
end FiveSorted
