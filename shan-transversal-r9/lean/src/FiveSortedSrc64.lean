import FiveSortedSrc63

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4096 : Array Src := #[.base (.forbidden [(3,49),(2,72),(1,132)]),.base (.forbidden [(1,49),(2,72),(3,258)]),.base (.forbidden [(2,49),(1,72),(0,258)]),.base (.forbidden [(2,49),(1,72),(3,258)]),.base (.forbidden [(2,49),(3,72),(1,258)]),.base (.forbidden [(3,49),(0,72),(1,258)]),.base (.forbidden [(3,49),(1,72),(0,258)]),.base (.forbidden [(3,49),(1,72),(2,258)])]
private theorem ok4096 : sourceBatch canon pool i pins db 4096 t4096=true := by decide +kernel
theorem src4104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4104 := sourceExtend h (src4096 h) ok4096
private def t4104 : Array Src := #[.base (.forbidden [(3,49),(2,72),(0,258)]),.base (.forbidden [(3,49),(2,72),(1,258)]),.base (.forbidden [(0,49),(2,72),(3,260)]),.base (.forbidden [(0,49),(3,72),(1,260)]),.base (.forbidden [(1,49),(2,72),(3,260)]),.base (.forbidden [(1,49),(3,72),(0,260)]),.base (.forbidden [(1,49),(3,72),(2,260)]),.base (.forbidden [(3,49),(0,72),(1,260)])]
private theorem ok4104 : sourceBatch canon pool i pins db 4104 t4104=true := by decide +kernel
theorem src4112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4112 := sourceExtend h (src4104 h) ok4104
private def t4112 : Array Src := #[.base (.forbidden [(3,49),(0,72),(2,260)]),.base (.forbidden [(3,49),(1,72),(0,260)]),.base (.forbidden [(3,49),(1,72),(2,260)]),.base (.forbidden [(3,49),(2,72),(1,260)]),.base (.forbidden [(0,49),(1,72),(2,384)]),.base (.forbidden [(0,49),(1,72),(3,384)]),.base (.forbidden [(0,49),(2,72),(3,384)]),.base (.forbidden [(0,49),(3,72),(2,384)])]
private theorem ok4112 : sourceBatch canon pool i pins db 4112 t4112=true := by decide +kernel
theorem src4120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4120 := sourceExtend h (src4112 h) ok4112
private def t4120 : Array Src := #[.base (.forbidden [(1,49),(0,72),(2,384)]),.base (.forbidden [(1,49),(0,72),(3,384)]),.base (.forbidden [(1,49),(2,72),(3,384)]),.base (.forbidden [(1,49),(3,72),(2,384)]),.base (.forbidden [(2,49),(0,72),(3,384)]),.base (.forbidden [(2,49),(1,72),(3,384)]),.base (.forbidden [(3,49),(0,72),(2,384)]),.base (.forbidden [(3,49),(1,72),(2,384)])]
private theorem ok4120 : sourceBatch canon pool i pins db 4120 t4120=true := by decide +kernel
theorem src4128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4128 := sourceExtend h (src4120 h) ok4120
private def t4128 : Array Src := #[.base (.forbidden [(0,49),(2,72),(1,514)]),.base (.forbidden [(0,49),(3,72),(1,514)]),.base (.forbidden [(0,49),(3,72),(2,514)]),.base (.forbidden [(1,49),(0,72),(2,514)]),.base (.forbidden [(2,49),(1,72),(0,514)]),.base (.forbidden [(2,49),(1,72),(3,514)]),.base (.forbidden [(2,49),(3,72),(1,514)]),.base (.forbidden [(3,49),(0,72),(1,514)])]
private theorem ok4128 : sourceBatch canon pool i pins db 4128 t4128=true := by decide +kernel
theorem src4136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4136 := sourceExtend h (src4128 h) ok4128
private def t4136 : Array Src := #[.base (.forbidden [(3,49),(0,72),(2,514)]),.base (.forbidden [(3,49),(1,72),(0,514)]),.base (.forbidden [(3,49),(2,72),(1,514)]),.base (.forbidden [(0,49),(3,72),(1,516)]),.base (.forbidden [(0,49),(3,72),(2,516)]),.base (.forbidden [(1,49),(3,72),(2,516)]),.base (.forbidden [(2,49),(3,72),(1,516)]),.base (.forbidden [(3,49),(0,72),(1,516)])]
private theorem ok4136 : sourceBatch canon pool i pins db 4136 t4136=true := by decide +kernel
theorem src4144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4144 := sourceExtend h (src4136 h) ok4136
private def t4144 : Array Src := #[.base (.forbidden [(3,49),(0,72),(2,516)]),.base (.forbidden [(3,49),(1,72),(2,516)]),.base (.forbidden [(3,49),(2,72),(1,516)]),.base (.forbidden [(0,49),(1,72),(3,640)]),.base (.forbidden [(0,49),(2,72),(3,640)]),.base (.forbidden [(1,49),(0,72),(3,640)]),.base (.forbidden [(1,49),(2,72),(3,640)]),.base (.forbidden [(2,49),(0,72),(3,640)])]
private theorem ok4144 : sourceBatch canon pool i pins db 4144 t4144=true := by decide +kernel
theorem src4152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4152 := sourceExtend h (src4144 h) ok4144
private def t4152 : Array Src := #[.base (.forbidden [(2,49),(1,72),(3,640)]),.base (.forbidden [(0,49),(2,72),(1,768)]),.base (.forbidden [(0,49),(3,72),(1,768)]),.base (.forbidden [(0,49),(3,72),(2,768)]),.base (.forbidden [(1,49),(0,72),(3,768)]),.base (.forbidden [(1,49),(2,72),(0,768)]),.base (.forbidden [(1,49),(3,72),(0,768)]),.base (.forbidden [(1,49),(3,72),(2,768)])]
private theorem ok4152 : sourceBatch canon pool i pins db 4152 t4152=true := by decide +kernel
theorem src4160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4160 := sourceExtend h (src4152 h) ok4152
end FiveSorted
