import FiveSortedSrc66

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4288 : Array Src := #[.base (.forbidden [(0,49),(1,132),(2,514)]),.base (.forbidden [(0,49),(1,132),(3,514)]),.base (.forbidden [(1,49),(0,132),(2,514)]),.base (.forbidden [(1,49),(0,132),(3,514)]),.base (.forbidden [(1,49),(2,132),(0,514)]),.base (.forbidden [(2,49),(0,132),(1,514)]),.base (.forbidden [(2,49),(0,132),(3,514)]),.base (.forbidden [(2,49),(1,132),(3,514)])]
private theorem ok4288 : sourceBatch canon pool i pins db 4288 t4288=true := by decide +kernel
theorem src4296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4296 := sourceExtend h (src4288 h) ok4288
private def t4296 : Array Src := #[.base (.forbidden [(3,49),(0,132),(1,514)]),.base (.forbidden [(3,49),(0,132),(2,514)]),.base (.forbidden [(3,49),(1,132),(0,514)]),.base (.forbidden [(3,49),(1,132),(2,514)]),.base (.forbidden [(3,49),(2,132),(0,514)]),.base (.forbidden [(0,49),(1,132),(2,520)]),.base (.forbidden [(0,49),(1,132),(3,520)]),.base (.forbidden [(1,49),(0,132),(2,520)])]
private theorem ok4296 : sourceBatch canon pool i pins db 4296 t4296=true := by decide +kernel
theorem src4304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4304 := sourceExtend h (src4296 h) ok4296
private def t4304 : Array Src := #[.base (.forbidden [(1,49),(0,132),(3,520)]),.base (.forbidden [(1,49),(2,132),(0,520)]),.base (.forbidden [(1,49),(2,132),(3,520)]),.base (.forbidden [(2,49),(0,132),(1,520)]),.base (.forbidden [(2,49),(0,132),(3,520)]),.base (.forbidden [(2,49),(1,132),(0,520)]),.base (.forbidden [(2,49),(1,132),(3,520)]),.base (.forbidden [(3,49),(0,132),(1,520)])]
private theorem ok4304 : sourceBatch canon pool i pins db 4304 t4304=true := by decide +kernel
theorem src4312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4312 := sourceExtend h (src4304 h) ok4304
private def t4312 : Array Src := #[.base (.forbidden [(3,49),(0,132),(2,520)]),.base (.forbidden [(3,49),(1,132),(0,520)]),.base (.forbidden [(3,49),(1,132),(2,520)]),.base (.forbidden [(3,49),(2,132),(0,520)]),.base (.forbidden [(3,49),(2,132),(1,520)]),.base (.forbidden [(0,49),(1,132),(2,576)]),.base (.forbidden [(0,49),(1,132),(3,576)]),.base (.forbidden [(1,49),(0,132),(2,576)])]
private theorem ok4312 : sourceBatch canon pool i pins db 4312 t4312=true := by decide +kernel
theorem src4320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4320 := sourceExtend h (src4312 h) ok4312
private def t4320 : Array Src := #[.base (.forbidden [(1,49),(0,132),(3,576)]),.base (.forbidden [(1,49),(2,132),(0,576)]),.base (.forbidden [(1,49),(2,132),(3,576)]),.base (.forbidden [(2,49),(0,132),(1,576)]),.base (.forbidden [(2,49),(0,132),(3,576)]),.base (.forbidden [(2,49),(1,132),(0,576)]),.base (.forbidden [(2,49),(1,132),(3,576)]),.base (.forbidden [(3,49),(0,132),(1,576)])]
private theorem ok4320 : sourceBatch canon pool i pins db 4320 t4320=true := by decide +kernel
theorem src4328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4328 := sourceExtend h (src4320 h) ok4320
private def t4328 : Array Src := #[.base (.forbidden [(3,49),(0,132),(2,576)]),.base (.forbidden [(3,49),(1,132),(0,576)]),.base (.forbidden [(3,49),(1,132),(2,576)]),.base (.forbidden [(3,49),(2,132),(0,576)]),.base (.forbidden [(3,49),(2,132),(1,576)]),.base (.forbidden [(0,49),(1,132),(2,768)]),.base (.forbidden [(0,49),(1,132),(3,768)]),.base (.forbidden [(0,49),(2,132),(3,768)])]
private theorem ok4328 : sourceBatch canon pool i pins db 4328 t4328=true := by decide +kernel
theorem src4336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4336 := sourceExtend h (src4328 h) ok4328
private def t4336 : Array Src := #[.base (.forbidden [(1,49),(0,132),(2,768)]),.base (.forbidden [(1,49),(0,132),(3,768)]),.base (.forbidden [(1,49),(2,132),(0,768)]),.base (.forbidden [(1,49),(2,132),(3,768)]),.base (.forbidden [(2,49),(0,132),(1,768)]),.base (.forbidden [(2,49),(1,132),(0,768)]),.base (.forbidden [(2,49),(1,132),(3,768)]),.base (.forbidden [(3,49),(0,132),(1,768)])]
private theorem ok4336 : sourceBatch canon pool i pins db 4336 t4336=true := by decide +kernel
theorem src4344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4344 := sourceExtend h (src4336 h) ok4336
private def t4344 : Array Src := #[.base (.forbidden [(3,49),(0,132),(2,768)]),.base (.forbidden [(3,49),(1,132),(0,768)]),.base (.forbidden [(3,49),(1,132),(2,768)]),.base (.forbidden [(3,49),(2,132),(0,768)]),.base (.forbidden [(3,49),(2,132),(1,768)]),.base (.forbidden [(0,49),(1,136),(2,258)]),.base (.forbidden [(0,49),(1,136),(3,258)]),.base (.forbidden [(0,49),(2,136),(1,258)])]
private theorem ok4344 : sourceBatch canon pool i pins db 4344 t4344=true := by decide +kernel
theorem src4352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4352 := sourceExtend h (src4344 h) ok4344
end FiveSorted
