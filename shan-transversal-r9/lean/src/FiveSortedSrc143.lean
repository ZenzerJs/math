import FiveSortedSrc142

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9152 : Array Src := #[.base (.forbidden [(2,24),(0,129),(3,258),(1,516)]),.base (.forbidden [(3,24),(0,129),(1,258),(2,516)]),.base (.forbidden [(1,24),(0,129),(2,258),(3,544)]),.base (.forbidden [(1,24),(0,129),(3,258),(2,544)]),.base (.forbidden [(2,24),(0,129),(3,258),(1,544)]),.base (.forbidden [(3,24),(0,129),(1,258),(2,544)]),.base (.forbidden [(1,24),(0,129),(2,258),(3,576)]),.base (.forbidden [(1,24),(0,129),(3,258),(2,576)])]
private theorem ok9152 : sourceBatch canon pool i pins db 9152 t9152=true := by decide +kernel
theorem src9160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9160 := sourceExtend h (src9152 h) ok9152
private def t9160 : Array Src := #[.base (.forbidden [(2,24),(0,129),(1,258),(3,576)]),.base (.forbidden [(2,24),(0,129),(3,258),(1,576)]),.base (.forbidden [(3,24),(0,129),(1,258),(2,576)]),.base (.forbidden [(3,24),(0,129),(2,258),(1,576)]),.base (.forbidden [(1,24),(0,129),(2,260),(3,514)]),.base (.forbidden [(1,24),(0,129),(3,260),(2,514)]),.base (.forbidden [(2,24),(0,129),(1,260),(3,514)]),.base (.forbidden [(2,24),(0,129),(3,260),(1,514)])]
private theorem ok9160 : sourceBatch canon pool i pins db 9160 t9160=true := by decide +kernel
theorem src9168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9168 := sourceExtend h (src9160 h) ok9160
private def t9168 : Array Src := #[.base (.forbidden [(3,24),(0,129),(2,260),(1,514)]),.base (.forbidden [(1,24),(0,129),(2,288),(3,514)]),.base (.forbidden [(1,24),(0,129),(3,288),(2,514)]),.base (.forbidden [(2,24),(0,129),(1,288),(3,514)]),.base (.forbidden [(2,24),(0,129),(3,288),(1,514)]),.base (.forbidden [(3,24),(0,129),(1,288),(2,514)]),.base (.forbidden [(3,24),(0,129),(2,288),(1,514)]),.base (.forbidden [(1,24),(0,129),(2,320),(3,514)])]
private theorem ok9168 : sourceBatch canon pool i pins db 9168 t9168=true := by decide +kernel
theorem src9176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9176 := sourceExtend h (src9168 h) ok9168
private def t9176 : Array Src := #[.base (.forbidden [(1,24),(0,129),(3,320),(2,514)]),.base (.forbidden [(2,24),(0,129),(1,320),(3,514)]),.base (.forbidden [(2,24),(0,129),(3,320),(1,514)]),.base (.forbidden [(3,24),(0,129),(1,320),(2,514)]),.base (.forbidden [(3,24),(0,129),(2,320),(1,514)]),.base (.forbidden [(0,24),(1,130),(3,257),(2,516)]),.base (.forbidden [(1,24),(0,130),(3,257),(2,516)]),.base (.forbidden [(2,24),(0,130),(1,257),(3,516)])]
private theorem ok9176 : sourceBatch canon pool i pins db 9176 t9176=true := by decide +kernel
theorem src9184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9184 := sourceExtend h (src9176 h) ok9176
private def t9184 : Array Src := #[.base (.forbidden [(2,24),(1,130),(3,257),(0,516)]),.base (.forbidden [(3,24),(1,130),(2,257),(0,516)]),.base (.forbidden [(0,24),(1,130),(3,257),(2,544)]),.base (.forbidden [(1,24),(0,130),(3,257),(2,544)]),.base (.forbidden [(2,24),(0,130),(1,257),(3,544)]),.base (.forbidden [(2,24),(0,130),(3,257),(1,544)]),.base (.forbidden [(3,24),(0,130),(1,257),(2,544)]),.base (.forbidden [(3,24),(0,130),(2,257),(1,544)])]
private theorem ok9184 : sourceBatch canon pool i pins db 9184 t9184=true := by decide +kernel
theorem src9192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9192 := sourceExtend h (src9184 h) ok9184
private def t9192 : Array Src := #[.base (.forbidden [(3,24),(1,130),(2,257),(0,544)]),.base (.forbidden [(0,24),(1,130),(2,257),(3,576)]),.base (.forbidden [(0,24),(1,130),(3,257),(2,576)]),.base (.forbidden [(1,24),(0,130),(3,257),(2,576)]),.base (.forbidden [(2,24),(0,130),(1,257),(3,576)]),.base (.forbidden [(2,24),(0,130),(3,257),(1,576)]),.base (.forbidden [(2,24),(1,130),(3,257),(0,576)]),.base (.forbidden [(3,24),(0,130),(1,257),(2,576)])]
private theorem ok9192 : sourceBatch canon pool i pins db 9192 t9192=true := by decide +kernel
theorem src9200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9200 := sourceExtend h (src9192 h) ok9192
private def t9200 : Array Src := #[.base (.forbidden [(3,24),(0,130),(2,257),(1,576)]),.base (.forbidden [(3,24),(1,130),(2,257),(0,576)]),.base (.forbidden [(1,24),(0,130),(3,260),(2,513)]),.base (.forbidden [(2,24),(0,130),(1,260),(3,513)]),.base (.forbidden [(2,24),(0,130),(3,260),(1,513)]),.base (.forbidden [(2,24),(1,130),(0,260),(3,513)]),.base (.forbidden [(3,24),(0,130),(1,260),(2,513)]),.base (.forbidden [(3,24),(0,130),(2,260),(1,513)])]
private theorem ok9200 : sourceBatch canon pool i pins db 9200 t9200=true := by decide +kernel
theorem src9208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9208 := sourceExtend h (src9200 h) ok9200
private def t9208 : Array Src := #[.base (.forbidden [(3,24),(1,130),(0,260),(2,513)]),.base (.forbidden [(0,24),(1,130),(2,288),(3,513)]),.base (.forbidden [(1,24),(0,130),(2,288),(3,513)]),.base (.forbidden [(1,24),(0,130),(3,288),(2,513)]),.base (.forbidden [(2,24),(0,130),(1,288),(3,513)]),.base (.forbidden [(2,24),(0,130),(3,288),(1,513)]),.base (.forbidden [(2,24),(1,130),(0,288),(3,513)]),.base (.forbidden [(3,24),(0,130),(1,288),(2,513)])]
private theorem ok9208 : sourceBatch canon pool i pins db 9208 t9208=true := by decide +kernel
theorem src9216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9216 := sourceExtend h (src9208 h) ok9208
end FiveSorted
