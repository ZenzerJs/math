import FiveSortedSrc138

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8896 : Array Src := #[.base (.forbidden [(3,24),(0,36),(1,320),(2,513)]),.base (.forbidden [(3,24),(2,36),(0,320),(1,513)]),.base (.forbidden [(3,24),(2,36),(1,320),(0,513)]),.base (.forbidden [(0,24),(3,36),(1,320),(2,514)]),.base (.forbidden [(1,24),(3,36),(0,320),(2,514)]),.base (.forbidden [(3,24),(0,36),(1,320),(2,514)]),.base (.forbidden [(3,24),(2,36),(0,320),(1,514)]),.base (.forbidden [(1,24),(2,68),(0,129),(3,258)])]
private theorem ok8896 : sourceBatch canon pool i pins db 8896 t8896=true := by decide +kernel
theorem src8904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8904 := sourceExtend h (src8896 h) ok8896
private def t8904 : Array Src := #[.base (.forbidden [(1,24),(3,68),(0,129),(2,258)]),.base (.forbidden [(2,24),(1,68),(0,129),(3,258)]),.base (.forbidden [(2,24),(3,68),(0,129),(1,258)]),.base (.forbidden [(1,24),(2,68),(0,129),(3,288)]),.base (.forbidden [(1,24),(3,68),(0,129),(2,288)]),.base (.forbidden [(2,24),(1,68),(0,129),(3,288)]),.base (.forbidden [(2,24),(3,68),(0,129),(1,288)]),.base (.forbidden [(3,24),(1,68),(0,129),(2,288)])]
private theorem ok8904 : sourceBatch canon pool i pins db 8904 t8904=true := by decide +kernel
theorem src8912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8912 := sourceExtend h (src8904 h) ok8904
private def t8912 : Array Src := #[.base (.forbidden [(3,24),(2,68),(0,129),(1,288)]),.base (.forbidden [(1,24),(2,68),(0,129),(3,514)]),.base (.forbidden [(1,24),(3,68),(0,129),(2,514)]),.base (.forbidden [(2,24),(1,68),(0,129),(3,514)]),.base (.forbidden [(3,24),(1,68),(0,129),(2,514)]),.base (.forbidden [(1,24),(2,68),(0,129),(3,544)]),.base (.forbidden [(1,24),(3,68),(0,129),(2,544)]),.base (.forbidden [(2,24),(1,68),(0,129),(3,544)])]
private theorem ok8912 : sourceBatch canon pool i pins db 8912 t8912=true := by decide +kernel
theorem src8920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8920 := sourceExtend h (src8912 h) ok8912
private def t8920 : Array Src := #[.base (.forbidden [(2,24),(3,68),(0,129),(1,544)]),.base (.forbidden [(3,24),(1,68),(0,129),(2,544)]),.base (.forbidden [(3,24),(2,68),(0,129),(1,544)]),.base (.forbidden [(0,24),(2,68),(1,130),(3,257)]),.base (.forbidden [(0,24),(3,68),(1,130),(2,257)]),.base (.forbidden [(1,24),(3,68),(0,130),(2,257)]),.base (.forbidden [(2,24),(3,68),(0,130),(1,257)]),.base (.forbidden [(3,24),(0,68),(1,130),(2,257)])]
private theorem ok8920 : sourceBatch canon pool i pins db 8920 t8920=true := by decide +kernel
theorem src8928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8928 := sourceExtend h (src8920 h) ok8920
private def t8928 : Array Src := #[.base (.forbidden [(3,24),(2,68),(0,130),(1,257)]),.base (.forbidden [(1,24),(2,68),(0,130),(3,288)]),.base (.forbidden [(1,24),(3,68),(0,130),(2,288)]),.base (.forbidden [(2,24),(0,68),(1,130),(3,288)]),.base (.forbidden [(2,24),(1,68),(0,130),(3,288)]),.base (.forbidden [(2,24),(3,68),(1,130),(0,288)]),.base (.forbidden [(3,24),(0,68),(1,130),(2,288)]),.base (.forbidden [(3,24),(1,68),(0,130),(2,288)])]
private theorem ok8928 : sourceBatch canon pool i pins db 8928 t8928=true := by decide +kernel
theorem src8936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8936 := sourceExtend h (src8928 h) ok8928
private def t8936 : Array Src := #[.base (.forbidden [(3,24),(2,68),(0,130),(1,288)]),.base (.forbidden [(3,24),(2,68),(1,130),(0,288)]),.base (.forbidden [(1,24),(3,68),(0,130),(2,513)]),.base (.forbidden [(2,24),(3,68),(0,130),(1,513)]),.base (.forbidden [(3,24),(0,68),(1,130),(2,513)]),.base (.forbidden [(3,24),(1,68),(0,130),(2,513)]),.base (.forbidden [(3,24),(2,68),(0,130),(1,513)]),.base (.forbidden [(1,24),(2,68),(0,130),(3,544)])]
private theorem ok8936 : sourceBatch canon pool i pins db 8936 t8936=true := by decide +kernel
theorem src8944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8944 := sourceExtend h (src8936 h) ok8936
private def t8944 : Array Src := #[.base (.forbidden [(1,24),(3,68),(0,130),(2,544)]),.base (.forbidden [(2,24),(0,68),(1,130),(3,544)]),.base (.forbidden [(2,24),(3,68),(0,130),(1,544)]),.base (.forbidden [(2,24),(3,68),(1,130),(0,544)]),.base (.forbidden [(3,24),(0,68),(1,130),(2,544)]),.base (.forbidden [(3,24),(1,68),(0,130),(2,544)]),.base (.forbidden [(3,24),(2,68),(1,130),(0,544)]),.base (.forbidden [(0,24),(1,68),(2,160),(3,257)])]
private theorem ok8944 : sourceBatch canon pool i pins db 8944 t8944=true := by decide +kernel
theorem src8952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8952 := sourceExtend h (src8944 h) ok8944
private def t8952 : Array Src := #[.base (.forbidden [(0,24),(2,68),(1,160),(3,257)]),.base (.forbidden [(0,24),(3,68),(1,160),(2,257)]),.base (.forbidden [(0,24),(3,68),(2,160),(1,257)]),.base (.forbidden [(1,24),(0,68),(2,160),(3,257)]),.base (.forbidden [(1,24),(2,68),(0,160),(3,257)]),.base (.forbidden [(2,24),(0,68),(1,160),(3,257)]),.base (.forbidden [(2,24),(3,68),(0,160),(1,257)]),.base (.forbidden [(2,24),(3,68),(1,160),(0,257)])]
private theorem ok8952 : sourceBatch canon pool i pins db 8952 t8952=true := by decide +kernel
theorem src8960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8960 := sourceExtend h (src8952 h) ok8952
end FiveSorted
