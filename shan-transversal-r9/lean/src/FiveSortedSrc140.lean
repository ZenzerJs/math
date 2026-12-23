import FiveSortedSrc139

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8960 : Array Src := #[.base (.forbidden [(3,24),(0,68),(1,160),(2,257)]),.base (.forbidden [(3,24),(1,68),(2,160),(0,257)]),.base (.forbidden [(0,24),(1,68),(2,160),(3,258)]),.base (.forbidden [(0,24),(3,68),(1,160),(2,258)]),.base (.forbidden [(0,24),(3,68),(2,160),(1,258)]),.base (.forbidden [(2,24),(0,68),(1,160),(3,258)]),.base (.forbidden [(2,24),(3,68),(1,160),(0,258)]),.base (.forbidden [(3,24),(0,68),(1,160),(2,258)])]
private theorem ok8960 : sourceBatch canon pool i pins db 8960 t8960=true := by decide +kernel
theorem src8968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8968 := sourceExtend h (src8960 h) ok8960
private def t8968 : Array Src := #[.base (.forbidden [(3,24),(0,68),(2,160),(1,258)]),.base (.forbidden [(3,24),(1,68),(2,160),(0,258)]),.base (.forbidden [(0,24),(3,68),(1,160),(2,513)]),.base (.forbidden [(1,24),(3,68),(0,160),(2,513)]),.base (.forbidden [(1,24),(3,68),(2,160),(0,513)]),.base (.forbidden [(2,24),(0,68),(1,160),(3,513)]),.base (.forbidden [(2,24),(3,68),(1,160),(0,513)]),.base (.forbidden [(3,24),(0,68),(1,160),(2,513)])]
private theorem ok8968 : sourceBatch canon pool i pins db 8968 t8968=true := by decide +kernel
theorem src8976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8976 := sourceExtend h (src8968 h) ok8968
private def t8976 : Array Src := #[.base (.forbidden [(3,24),(0,68),(2,160),(1,513)]),.base (.forbidden [(3,24),(2,68),(1,160),(0,513)]),.base (.forbidden [(0,24),(1,68),(2,160),(3,514)]),.base (.forbidden [(0,24),(3,68),(1,160),(2,514)]),.base (.forbidden [(0,24),(3,68),(2,160),(1,514)]),.base (.forbidden [(2,24),(0,68),(1,160),(3,514)]),.base (.forbidden [(2,24),(3,68),(1,160),(0,514)]),.base (.forbidden [(3,24),(0,68),(1,160),(2,514)])]
private theorem ok8976 : sourceBatch canon pool i pins db 8976 t8976=true := by decide +kernel
theorem src8984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8984 := sourceExtend h (src8976 h) ok8976
private def t8984 : Array Src := #[.base (.forbidden [(3,24),(2,68),(0,160),(1,514)]),.base (.forbidden [(3,24),(2,68),(1,160),(0,514)]),.base (.forbidden [(0,24),(3,68),(1,257),(2,514)]),.base (.forbidden [(1,24),(0,68),(3,257),(2,514)]),.base (.forbidden [(1,24),(3,68),(0,257),(2,514)]),.base (.forbidden [(2,24),(1,68),(3,257),(0,514)]),.base (.forbidden [(0,24),(1,68),(2,257),(3,544)]),.base (.forbidden [(0,24),(1,68),(3,257),(2,544)])]
private theorem ok8984 : sourceBatch canon pool i pins db 8984 t8984=true := by decide +kernel
theorem src8992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8992 := sourceExtend h (src8984 h) ok8984
private def t8992 : Array Src := #[.base (.forbidden [(0,24),(3,68),(1,257),(2,544)]),.base (.forbidden [(0,24),(3,68),(2,257),(1,544)]),.base (.forbidden [(1,24),(0,68),(3,257),(2,544)]),.base (.forbidden [(2,24),(1,68),(3,257),(0,544)]),.base (.forbidden [(2,24),(3,68),(1,257),(0,544)]),.base (.forbidden [(0,24),(1,68),(3,258),(2,513)]),.base (.forbidden [(0,24),(2,68),(3,258),(1,513)]),.base (.forbidden [(1,24),(0,68),(3,258),(2,513)])]
private theorem ok8992 : sourceBatch canon pool i pins db 8992 t8992=true := by decide +kernel
theorem src9000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9000 := sourceExtend h (src8992 h) ok8992
private def t9000 : Array Src := #[.base (.forbidden [(1,24),(2,68),(0,258),(3,513)]),.base (.forbidden [(2,24),(0,68),(1,258),(3,513)]),.base (.forbidden [(2,24),(1,68),(0,258),(3,513)]),.base (.forbidden [(3,24),(1,68),(0,258),(2,513)]),.base (.forbidden [(0,24),(1,68),(3,258),(2,544)]),.base (.forbidden [(0,24),(2,68),(3,258),(1,544)]),.base (.forbidden [(0,24),(3,68),(1,258),(2,544)]),.base (.forbidden [(1,24),(0,68),(3,258),(2,544)])]
private theorem ok9000 : sourceBatch canon pool i pins db 9000 t9000=true := by decide +kernel
theorem src9008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9008 := sourceExtend h (src9000 h) ok9000
private def t9008 : Array Src := #[.base (.forbidden [(2,24),(1,68),(3,258),(0,544)]),.base (.forbidden [(3,24),(1,68),(0,258),(2,544)]),.base (.forbidden [(0,24),(1,68),(3,288),(2,513)]),.base (.forbidden [(0,24),(3,68),(2,288),(1,513)]),.base (.forbidden [(1,24),(0,68),(3,288),(2,513)]),.base (.forbidden [(1,24),(2,68),(0,288),(3,513)]),.base (.forbidden [(3,24),(0,68),(2,288),(1,513)]),.base (.forbidden [(3,24),(1,68),(0,288),(2,513)])]
private theorem ok9008 : sourceBatch canon pool i pins db 9008 t9008=true := by decide +kernel
theorem src9016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9016 := sourceExtend h (src9008 h) ok9008
private def t9016 : Array Src := #[.base (.forbidden [(3,24),(1,68),(2,288),(0,513)]),.base (.forbidden [(3,24),(2,68),(0,288),(1,513)]),.base (.forbidden [(0,24),(2,68),(1,288),(3,514)]),.base (.forbidden [(0,24),(3,68),(2,288),(1,514)]),.base (.forbidden [(1,24),(0,68),(3,288),(2,514)]),.base (.forbidden [(3,24),(0,68),(1,288),(2,514)]),.base (.forbidden [(3,24),(1,68),(0,288),(2,514)]),.base (.forbidden [(3,24),(1,68),(2,288),(0,514)])]
private theorem ok9016 : sourceBatch canon pool i pins db 9016 t9016=true := by decide +kernel
theorem src9024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9024 := sourceExtend h (src9016 h) ok9016
end FiveSorted
