import FiveSortedSrc62

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4032 : Array Src := #[.base (.forbidden [(2,49),(1,68),(3,384)]),.base (.forbidden [(3,49),(0,68),(2,384)]),.base (.forbidden [(3,49),(1,68),(2,384)]),.base (.forbidden [(2,49),(3,68),(0,514)]),.base (.forbidden [(2,49),(3,68),(1,514)]),.base (.forbidden [(3,49),(0,68),(1,514)]),.base (.forbidden [(3,49),(0,68),(2,514)]),.base (.forbidden [(3,49),(1,68),(0,514)])]
private theorem ok4032 : sourceBatch canon pool i pins db 4032 t4032=true := by decide +kernel
theorem src4040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4040 := sourceExtend h (src4032 h) ok4032
private def t4040 : Array Src := #[.base (.forbidden [(3,49),(2,68),(0,514)]),.base (.forbidden [(3,49),(2,68),(1,514)]),.base (.forbidden [(0,49),(1,68),(2,520)]),.base (.forbidden [(0,49),(3,68),(2,520)]),.base (.forbidden [(1,49),(3,68),(0,520)]),.base (.forbidden [(2,49),(1,68),(3,520)]),.base (.forbidden [(2,49),(3,68),(1,520)]),.base (.forbidden [(3,49),(0,68),(1,520)])]
private theorem ok4040 : sourceBatch canon pool i pins db 4040 t4040=true := by decide +kernel
theorem src4048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4048 := sourceExtend h (src4040 h) ok4040
private def t4048 : Array Src := #[.base (.forbidden [(3,49),(0,68),(2,520)]),.base (.forbidden [(3,49),(1,68),(0,520)]),.base (.forbidden [(3,49),(1,68),(2,520)]),.base (.forbidden [(3,49),(2,68),(0,520)]),.base (.forbidden [(3,49),(2,68),(1,520)]),.base (.forbidden [(0,49),(1,68),(3,640)]),.base (.forbidden [(0,49),(2,68),(3,640)]),.base (.forbidden [(1,49),(0,68),(3,640)])]
private theorem ok4048 : sourceBatch canon pool i pins db 4048 t4048=true := by decide +kernel
theorem src4056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4056 := sourceExtend h (src4048 h) ok4048
private def t4056 : Array Src := #[.base (.forbidden [(1,49),(2,68),(3,640)]),.base (.forbidden [(2,49),(0,68),(3,640)]),.base (.forbidden [(2,49),(1,68),(3,640)]),.base (.forbidden [(0,49),(1,68),(2,768)]),.base (.forbidden [(0,49),(2,68),(1,768)]),.base (.forbidden [(0,49),(3,68),(1,768)]),.base (.forbidden [(1,49),(2,68),(0,768)]),.base (.forbidden [(1,49),(3,68),(0,768)])]
private theorem ok4056 : sourceBatch canon pool i pins db 4056 t4056=true := by decide +kernel
theorem src4064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4064 := sourceExtend h (src4056 h) ok4056
private def t4064 : Array Src := #[.base (.forbidden [(2,49),(0,68),(1,768)]),.base (.forbidden [(2,49),(1,68),(0,768)]),.base (.forbidden [(2,49),(3,68),(0,768)]),.base (.forbidden [(2,49),(3,68),(1,768)]),.base (.forbidden [(3,49),(0,68),(1,768)]),.base (.forbidden [(3,49),(0,68),(2,768)]),.base (.forbidden [(3,49),(1,68),(0,768)]),.base (.forbidden [(3,49),(1,68),(2,768)])]
private theorem ok4064 : sourceBatch canon pool i pins db 4064 t4064=true := by decide +kernel
theorem src4072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4072 := sourceExtend h (src4064 h) ok4064
private def t4072 : Array Src := #[.base (.forbidden [(3,49),(2,68),(0,768)]),.base (.forbidden [(3,49),(2,68),(1,768)]),.base (.forbidden [(1,49),(2,72),(0,130)]),.base (.forbidden [(1,49),(3,72),(0,130)]),.base (.forbidden [(2,49),(0,72),(1,130)]),.base (.forbidden [(2,49),(3,72),(0,130)]),.base (.forbidden [(2,49),(3,72),(1,130)]),.base (.forbidden [(3,49),(0,72),(1,130)])]
private theorem ok4072 : sourceBatch canon pool i pins db 4072 t4072=true := by decide +kernel
theorem src4080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4080 := sourceExtend h (src4072 h) ok4072
private def t4080 : Array Src := #[.base (.forbidden [(3,49),(1,72),(0,130)]),.base (.forbidden [(3,49),(2,72),(0,130)]),.base (.forbidden [(3,49),(2,72),(1,130)]),.base (.forbidden [(0,49),(2,72),(1,132)]),.base (.forbidden [(0,49),(3,72),(1,132)]),.base (.forbidden [(1,49),(0,72),(2,132)]),.base (.forbidden [(1,49),(2,72),(0,132)]),.base (.forbidden [(1,49),(3,72),(0,132)])]
private theorem ok4080 : sourceBatch canon pool i pins db 4080 t4080=true := by decide +kernel
theorem src4088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4088 := sourceExtend h (src4080 h) ok4080
private def t4088 : Array Src := #[.base (.forbidden [(2,49),(0,72),(1,132)]),.base (.forbidden [(2,49),(3,72),(0,132)]),.base (.forbidden [(2,49),(3,72),(1,132)]),.base (.forbidden [(3,49),(0,72),(1,132)]),.base (.forbidden [(3,49),(0,72),(2,132)]),.base (.forbidden [(3,49),(1,72),(0,132)]),.base (.forbidden [(3,49),(1,72),(2,132)]),.base (.forbidden [(3,49),(2,72),(0,132)])]
private theorem ok4088 : sourceBatch canon pool i pins db 4088 t4088=true := by decide +kernel
theorem src4096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4096 := sourceExtend h (src4088 h) ok4088
end FiveSorted
