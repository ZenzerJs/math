import FiveSortedSrc137

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8832 : Array Src := #[.base (.forbidden [(1,24),(3,36),(0,130),(2,257)]),.base (.forbidden [(3,24),(1,36),(0,130),(2,257)]),.base (.forbidden [(3,24),(2,36),(0,130),(1,257)]),.base (.forbidden [(0,24),(3,36),(1,130),(2,320)]),.base (.forbidden [(1,24),(2,36),(0,130),(3,320)]),.base (.forbidden [(1,24),(3,36),(0,130),(2,320)]),.base (.forbidden [(2,24),(3,36),(0,130),(1,320)]),.base (.forbidden [(3,24),(2,36),(0,130),(1,320)])]
private theorem ok8832 : sourceBatch canon pool i pins db 8832 t8832=true := by decide +kernel
theorem src8840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8840 := sourceExtend h (src8832 h) ok8832
private def t8840 : Array Src := #[.base (.forbidden [(3,24),(2,36),(1,130),(0,320)]),.base (.forbidden [(0,24),(3,36),(1,130),(2,513)]),.base (.forbidden [(1,24),(3,36),(0,130),(2,513)]),.base (.forbidden [(0,24),(2,36),(1,130),(3,576)]),.base (.forbidden [(0,24),(3,36),(1,130),(2,576)]),.base (.forbidden [(1,24),(3,36),(0,130),(2,576)]),.base (.forbidden [(2,24),(3,36),(0,130),(1,576)]),.base (.forbidden [(3,24),(0,36),(1,130),(2,576)])]
private theorem ok8840 : sourceBatch canon pool i pins db 8840 t8840=true := by decide +kernel
theorem src8848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8848 := sourceExtend h (src8840 h) ok8840
private def t8848 : Array Src := #[.base (.forbidden [(3,24),(2,36),(0,130),(1,576)]),.base (.forbidden [(3,24),(2,36),(1,130),(0,576)]),.base (.forbidden [(0,24),(2,36),(3,192),(1,257)]),.base (.forbidden [(0,24),(3,36),(2,192),(1,257)]),.base (.forbidden [(1,24),(0,36),(2,192),(3,257)]),.base (.forbidden [(1,24),(0,36),(3,192),(2,257)]),.base (.forbidden [(1,24),(3,36),(2,192),(0,257)]),.base (.forbidden [(2,24),(3,36),(1,192),(0,257)])]
private theorem ok8848 : sourceBatch canon pool i pins db 8848 t8848=true := by decide +kernel
theorem src8856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8856 := sourceExtend h (src8848 h) ok8848
private def t8856 : Array Src := #[.base (.forbidden [(3,24),(0,36),(2,192),(1,257)]),.base (.forbidden [(3,24),(1,36),(2,192),(0,257)]),.base (.forbidden [(0,24),(1,36),(2,192),(3,258)]),.base (.forbidden [(0,24),(3,36),(2,192),(1,258)]),.base (.forbidden [(1,24),(0,36),(3,192),(2,258)]),.base (.forbidden [(1,24),(3,36),(2,192),(0,258)]),.base (.forbidden [(2,24),(0,36),(3,192),(1,258)]),.base (.forbidden [(2,24),(3,36),(1,192),(0,258)])]
private theorem ok8856 : sourceBatch canon pool i pins db 8856 t8856=true := by decide +kernel
theorem src8864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8864 := sourceExtend h (src8856 h) ok8856
private def t8864 : Array Src := #[.base (.forbidden [(3,24),(0,36),(2,192),(1,258)]),.base (.forbidden [(3,24),(1,36),(2,192),(0,258)]),.base (.forbidden [(3,24),(2,36),(1,192),(0,258)]),.base (.forbidden [(0,24),(1,36),(2,192),(3,513)]),.base (.forbidden [(0,24),(1,36),(3,192),(2,513)]),.base (.forbidden [(0,24),(3,36),(2,192),(1,513)]),.base (.forbidden [(1,24),(3,36),(2,192),(0,513)]),.base (.forbidden [(2,24),(3,36),(1,192),(0,513)])]
private theorem ok8864 : sourceBatch canon pool i pins db 8864 t8864=true := by decide +kernel
theorem src8872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8872 := sourceExtend h (src8864 h) ok8864
private def t8872 : Array Src := #[.base (.forbidden [(3,24),(0,36),(2,192),(1,513)]),.base (.forbidden [(3,24),(1,36),(2,192),(0,513)]),.base (.forbidden [(3,24),(2,36),(1,192),(0,513)]),.base (.forbidden [(0,24),(2,36),(3,192),(1,514)]),.base (.forbidden [(0,24),(3,36),(2,192),(1,514)]),.base (.forbidden [(1,24),(3,36),(2,192),(0,514)]),.base (.forbidden [(2,24),(0,36),(3,192),(1,514)]),.base (.forbidden [(2,24),(3,36),(1,192),(0,514)])]
private theorem ok8872 : sourceBatch canon pool i pins db 8872 t8872=true := by decide +kernel
theorem src8880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8880 := sourceExtend h (src8872 h) ok8872
private def t8880 : Array Src := #[.base (.forbidden [(3,24),(0,36),(2,192),(1,514)]),.base (.forbidden [(3,24),(1,36),(2,192),(0,514)]),.base (.forbidden [(3,24),(2,36),(1,192),(0,514)]),.base (.forbidden [(2,24),(3,36),(0,257),(1,514)]),.base (.forbidden [(3,24),(0,36),(2,257),(1,514)]),.base (.forbidden [(0,24),(3,36),(1,257),(2,576)]),.base (.forbidden [(0,24),(3,36),(2,257),(1,576)]),.base (.forbidden [(1,24),(0,36),(3,257),(2,576)])]
private theorem ok8880 : sourceBatch canon pool i pins db 8880 t8880=true := by decide +kernel
theorem src8888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8888 := sourceExtend h (src8880 h) ok8880
private def t8888 : Array Src := #[.base (.forbidden [(3,24),(0,36),(2,257),(1,576)]),.base (.forbidden [(3,24),(2,36),(0,257),(1,576)]),.base (.forbidden [(3,24),(2,36),(1,258),(0,513)]),.base (.forbidden [(1,24),(3,36),(0,258),(2,576)]),.base (.forbidden [(2,24),(3,36),(0,258),(1,576)]),.base (.forbidden [(2,24),(3,36),(1,258),(0,576)]),.base (.forbidden [(3,24),(2,36),(0,258),(1,576)]),.base (.forbidden [(0,24),(3,36),(1,320),(2,513)])]
private theorem ok8888 : sourceBatch canon pool i pins db 8888 t8888=true := by decide +kernel
theorem src8896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8896 := sourceExtend h (src8888 h) ok8888
end FiveSorted
