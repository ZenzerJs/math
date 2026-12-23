import FiveSortedSrc123

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7936 : Array Src := #[.base (.forbidden [(3,144),(1,264),(2,544)]),.base (.forbidden [(0,144),(2,288),(1,514)]),.base (.forbidden [(0,144),(2,288),(3,514)]),.base (.forbidden [(0,144),(3,288),(1,514)]),.base (.forbidden [(0,144),(3,288),(2,514)]),.base (.forbidden [(1,144),(0,288),(2,514)]),.base (.forbidden [(1,144),(0,288),(3,514)]),.base (.forbidden [(1,144),(2,288),(0,514)])]
private theorem ok7936 : sourceBatch canon pool i pins db 7936 t7936=true := by decide +kernel
theorem src7944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7944 := sourceExtend h (src7936 h) ok7936
private def t7944 : Array Src := #[.base (.forbidden [(1,144),(2,288),(3,514)]),.base (.forbidden [(1,144),(3,288),(0,514)]),.base (.forbidden [(1,144),(3,288),(2,514)]),.base (.forbidden [(2,144),(0,288),(1,514)]),.base (.forbidden [(2,144),(0,288),(3,514)]),.base (.forbidden [(2,144),(1,288),(0,514)]),.base (.forbidden [(2,144),(1,288),(3,514)]),.base (.forbidden [(2,144),(3,288),(0,514)])]
private theorem ok7944 : sourceBatch canon pool i pins db 7944 t7944=true := by decide +kernel
theorem src7952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7952 := sourceExtend h (src7944 h) ok7944
private def t7952 : Array Src := #[.base (.forbidden [(2,144),(3,288),(1,514)]),.base (.forbidden [(3,144),(0,288),(1,514)]),.base (.forbidden [(3,144),(0,288),(2,514)]),.base (.forbidden [(3,144),(1,288),(0,514)]),.base (.forbidden [(3,144),(1,288),(2,514)]),.base (.forbidden [(0,144),(1,288),(2,516)]),.base (.forbidden [(0,144),(2,288),(1,516)]),.base (.forbidden [(0,144),(3,288),(1,516)])]
private theorem ok7952 : sourceBatch canon pool i pins db 7952 t7952=true := by decide +kernel
theorem src7960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7960 := sourceExtend h (src7952 h) ok7952
private def t7960 : Array Src := #[.base (.forbidden [(0,144),(3,288),(2,516)]),.base (.forbidden [(1,144),(0,288),(2,516)]),.base (.forbidden [(1,144),(0,288),(3,516)]),.base (.forbidden [(1,144),(2,288),(0,516)]),.base (.forbidden [(1,144),(2,288),(3,516)]),.base (.forbidden [(1,144),(3,288),(0,516)]),.base (.forbidden [(1,144),(3,288),(2,516)]),.base (.forbidden [(2,144),(0,288),(1,516)])]
private theorem ok7960 : sourceBatch canon pool i pins db 7960 t7960=true := by decide +kernel
theorem src7968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7968 := sourceExtend h (src7960 h) ok7960
private def t7968 : Array Src := #[.base (.forbidden [(2,144),(0,288),(3,516)]),.base (.forbidden [(2,144),(1,288),(0,516)]),.base (.forbidden [(2,144),(1,288),(3,516)]),.base (.forbidden [(2,144),(3,288),(0,516)]),.base (.forbidden [(2,144),(3,288),(1,516)]),.base (.forbidden [(3,144),(0,288),(1,516)]),.base (.forbidden [(3,144),(0,288),(2,516)]),.base (.forbidden [(3,144),(1,288),(0,516)])]
private theorem ok7968 : sourceBatch canon pool i pins db 7968 t7968=true := by decide +kernel
theorem src7976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7976 := sourceExtend h (src7968 h) ok7968
private def t7976 : Array Src := #[.base (.forbidden [(3,144),(1,288),(2,516)]),.base (.forbidden [(3,144),(2,288),(0,516)]),.base (.forbidden [(3,144),(2,288),(1,516)]),.base (.forbidden [(0,144),(1,288),(2,520)]),.base (.forbidden [(0,144),(2,288),(1,520)]),.base (.forbidden [(0,144),(2,288),(3,520)]),.base (.forbidden [(0,144),(3,288),(1,520)]),.base (.forbidden [(0,144),(3,288),(2,520)])]
private theorem ok7976 : sourceBatch canon pool i pins db 7976 t7976=true := by decide +kernel
theorem src7984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7984 := sourceExtend h (src7976 h) ok7976
private def t7984 : Array Src := #[.base (.forbidden [(1,144),(0,288),(2,520)]),.base (.forbidden [(1,144),(0,288),(3,520)]),.base (.forbidden [(1,144),(2,288),(0,520)]),.base (.forbidden [(1,144),(2,288),(3,520)]),.base (.forbidden [(1,144),(3,288),(0,520)]),.base (.forbidden [(1,144),(3,288),(2,520)]),.base (.forbidden [(2,144),(0,288),(1,520)]),.base (.forbidden [(2,144),(0,288),(3,520)])]
private theorem ok7984 : sourceBatch canon pool i pins db 7984 t7984=true := by decide +kernel
theorem src7992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7992 := sourceExtend h (src7984 h) ok7984
private def t7992 : Array Src := #[.base (.forbidden [(2,144),(1,288),(0,520)]),.base (.forbidden [(2,144),(1,288),(3,520)]),.base (.forbidden [(2,144),(3,288),(0,520)]),.base (.forbidden [(2,144),(3,288),(1,520)]),.base (.forbidden [(3,144),(0,288),(1,520)]),.base (.forbidden [(3,144),(0,288),(2,520)]),.base (.forbidden [(3,144),(1,288),(0,520)]),.base (.forbidden [(3,144),(2,288),(0,520)])]
private theorem ok7992 : sourceBatch canon pool i pins db 7992 t7992=true := by decide +kernel
theorem src8000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8000 := sourceExtend h (src7992 h) ok7992
end FiveSorted
