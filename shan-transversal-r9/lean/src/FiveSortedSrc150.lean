import FiveSortedSrc149

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9600 : Array Src := #[.base (.forbidden [(1,36),(0,130),(3,257),(2,528)]),.base (.forbidden [(2,36),(0,130),(1,257),(3,528)]),.base (.forbidden [(2,36),(0,130),(3,257),(1,528)]),.base (.forbidden [(3,36),(0,130),(2,257),(1,528)]),.base (.forbidden [(0,36),(1,130),(2,257),(3,576)]),.base (.forbidden [(0,36),(1,130),(3,257),(2,576)]),.base (.forbidden [(1,36),(0,130),(3,257),(2,576)]),.base (.forbidden [(2,36),(0,130),(1,257),(3,576)])]
private theorem ok9600 : sourceBatch canon pool i pins db 9600 t9600=true := by decide +kernel
theorem src9608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9608 := sourceExtend h (src9600 h) ok9600
private def t9608 : Array Src := #[.base (.forbidden [(2,36),(0,130),(3,257),(1,576)]),.base (.forbidden [(2,36),(1,130),(3,257),(0,576)]),.base (.forbidden [(3,36),(0,130),(1,257),(2,576)]),.base (.forbidden [(3,36),(0,130),(2,257),(1,576)]),.base (.forbidden [(3,36),(1,130),(2,257),(0,576)]),.base (.forbidden [(0,36),(1,130),(2,264),(3,513)]),.base (.forbidden [(1,36),(0,130),(2,264),(3,513)]),.base (.forbidden [(1,36),(0,130),(3,264),(2,513)])]
private theorem ok9608 : sourceBatch canon pool i pins db 9608 t9608=true := by decide +kernel
theorem src9616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9616 := sourceExtend h (src9608 h) ok9608
private def t9616 : Array Src := #[.base (.forbidden [(2,36),(0,130),(1,264),(3,513)]),.base (.forbidden [(2,36),(1,130),(0,264),(3,513)]),.base (.forbidden [(3,36),(0,130),(2,264),(1,513)]),.base (.forbidden [(3,36),(1,130),(0,264),(2,513)]),.base (.forbidden [(1,36),(0,130),(2,272),(3,513)]),.base (.forbidden [(1,36),(0,130),(3,272),(2,513)]),.base (.forbidden [(2,36),(0,130),(3,272),(1,513)]),.base (.forbidden [(2,36),(1,130),(0,272),(3,513)])]
private theorem ok9616 : sourceBatch canon pool i pins db 9616 t9616=true := by decide +kernel
theorem src9624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9624 := sourceExtend h (src9616 h) ok9616
private def t9624 : Array Src := #[.base (.forbidden [(3,36),(0,130),(1,272),(2,513)]),.base (.forbidden [(3,36),(1,130),(0,272),(2,513)]),.base (.forbidden [(0,36),(1,130),(2,320),(3,513)]),.base (.forbidden [(0,36),(1,130),(3,320),(2,513)]),.base (.forbidden [(1,36),(0,130),(3,320),(2,513)]),.base (.forbidden [(2,36),(0,130),(1,320),(3,513)]),.base (.forbidden [(2,36),(0,130),(3,320),(1,513)]),.base (.forbidden [(2,36),(1,130),(0,320),(3,513)])]
private theorem ok9624 : sourceBatch canon pool i pins db 9624 t9624=true := by decide +kernel
theorem src9632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9632 := sourceExtend h (src9624 h) ok9624
private def t9632 : Array Src := #[.base (.forbidden [(3,36),(0,130),(1,320),(2,513)]),.base (.forbidden [(3,36),(0,130),(2,320),(1,513)]),.base (.forbidden [(3,36),(1,130),(0,320),(2,513)]),.base (.forbidden [(0,36),(1,136),(2,257),(3,514)]),.base (.forbidden [(0,36),(1,136),(3,257),(2,514)]),.base (.forbidden [(0,36),(2,136),(1,257),(3,514)]),.base (.forbidden [(1,36),(0,136),(3,257),(2,514)]),.base (.forbidden [(2,36),(0,136),(1,257),(3,514)])]
private theorem ok9632 : sourceBatch canon pool i pins db 9632 t9632=true := by decide +kernel
theorem src9640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9640 := sourceExtend h (src9632 h) ok9632
private def t9640 : Array Src := #[.base (.forbidden [(2,36),(0,136),(3,257),(1,514)]),.base (.forbidden [(2,36),(1,136),(0,257),(3,514)]),.base (.forbidden [(2,36),(1,136),(3,257),(0,514)]),.base (.forbidden [(3,36),(1,136),(0,257),(2,514)]),.base (.forbidden [(3,36),(1,136),(2,257),(0,514)]),.base (.forbidden [(3,36),(2,136),(0,257),(1,514)]),.base (.forbidden [(3,36),(2,136),(1,257),(0,514)]),.base (.forbidden [(0,36),(1,136),(2,258),(3,513)])]
private theorem ok9640 : sourceBatch canon pool i pins db 9640 t9640=true := by decide +kernel
theorem src9648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9648 := sourceExtend h (src9640 h) ok9640
private def t9648 : Array Src := #[.base (.forbidden [(0,36),(1,136),(3,258),(2,513)]),.base (.forbidden [(0,36),(2,136),(3,258),(1,513)]),.base (.forbidden [(1,36),(0,136),(2,258),(3,513)]),.base (.forbidden [(1,36),(0,136),(3,258),(2,513)]),.base (.forbidden [(1,36),(2,136),(0,258),(3,513)]),.base (.forbidden [(2,36),(0,136),(1,258),(3,513)]),.base (.forbidden [(2,36),(0,136),(3,258),(1,513)]),.base (.forbidden [(2,36),(1,136),(0,258),(3,513)])]
private theorem ok9648 : sourceBatch canon pool i pins db 9648 t9648=true := by decide +kernel
theorem src9656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9656 := sourceExtend h (src9648 h) ok9648
private def t9656 : Array Src := #[.base (.forbidden [(2,36),(1,136),(3,258),(0,513)]),.base (.forbidden [(3,36),(1,136),(2,258),(0,513)]),.base (.forbidden [(3,36),(2,136),(0,258),(1,513)]),.base (.forbidden [(0,36),(1,144),(2,257),(3,514)]),.base (.forbidden [(0,36),(1,144),(3,257),(2,514)]),.base (.forbidden [(0,36),(2,144),(1,257),(3,514)]),.base (.forbidden [(0,36),(2,144),(3,257),(1,514)]),.base (.forbidden [(1,36),(2,144),(3,257),(0,514)])]
private theorem ok9656 : sourceBatch canon pool i pins db 9656 t9656=true := by decide +kernel
theorem src9664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9664 := sourceExtend h (src9656 h) ok9656
end FiveSorted
