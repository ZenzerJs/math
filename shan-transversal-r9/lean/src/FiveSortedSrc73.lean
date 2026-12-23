import FiveSortedSrc72

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4672 : Array Src := #[.base (.forbidden [(2,49),(1,264),(0,576)]),.base (.forbidden [(2,49),(1,264),(3,576)]),.base (.forbidden [(2,49),(3,264),(0,576)]),.base (.forbidden [(2,49),(3,264),(1,576)]),.base (.forbidden [(3,49),(0,264),(1,576)]),.base (.forbidden [(3,49),(0,264),(2,576)]),.base (.forbidden [(3,49),(1,264),(2,576)]),.base (.forbidden [(3,49),(2,264),(0,576)])]
private theorem ok4672 : sourceBatch canon pool i pins db 4672 t4672=true := by decide +kernel
theorem src4680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4680 := sourceExtend h (src4672 h) ok4672
private def t4680 : Array Src := #[.base (.forbidden [(3,49),(2,264),(1,576)]),.base (.forbidden [(0,49),(1,264),(3,640)]),.base (.forbidden [(0,49),(2,264),(3,640)]),.base (.forbidden [(1,49),(0,264),(3,640)]),.base (.forbidden [(1,49),(2,264),(3,640)]),.base (.forbidden [(2,49),(0,264),(3,640)]),.base (.forbidden [(2,49),(1,264),(3,640)]),.base (.forbidden [(0,49),(3,320),(1,514)])]
private theorem ok4680 : sourceBatch canon pool i pins db 4680 t4680=true := by decide +kernel
theorem src4688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4688 := sourceExtend h (src4680 h) ok4680
private def t4688 : Array Src := #[.base (.forbidden [(1,49),(0,320),(2,514)]),.base (.forbidden [(1,49),(0,320),(3,514)]),.base (.forbidden [(1,49),(3,320),(0,514)]),.base (.forbidden [(1,49),(3,320),(2,514)]),.base (.forbidden [(2,49),(1,320),(3,514)]),.base (.forbidden [(2,49),(3,320),(0,514)]),.base (.forbidden [(2,49),(3,320),(1,514)]),.base (.forbidden [(3,49),(0,320),(1,514)])]
private theorem ok4688 : sourceBatch canon pool i pins db 4688 t4688=true := by decide +kernel
theorem src4696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4696 := sourceExtend h (src4688 h) ok4688
private def t4696 : Array Src := #[.base (.forbidden [(3,49),(0,320),(2,514)]),.base (.forbidden [(3,49),(1,320),(0,514)]),.base (.forbidden [(3,49),(1,320),(2,514)]),.base (.forbidden [(3,49),(2,320),(0,514)]),.base (.forbidden [(3,49),(2,320),(1,514)]),.base (.forbidden [(0,49),(1,320),(2,516)]),.base (.forbidden [(0,49),(1,320),(3,516)]),.base (.forbidden [(0,49),(3,320),(1,516)])]
private theorem ok4696 : sourceBatch canon pool i pins db 4696 t4696=true := by decide +kernel
theorem src4704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4704 := sourceExtend h (src4696 h) ok4696
private def t4704 : Array Src := #[.base (.forbidden [(0,49),(3,320),(2,516)]),.base (.forbidden [(1,49),(0,320),(2,516)]),.base (.forbidden [(1,49),(0,320),(3,516)]),.base (.forbidden [(1,49),(3,320),(0,516)]),.base (.forbidden [(1,49),(3,320),(2,516)]),.base (.forbidden [(2,49),(0,320),(1,516)]),.base (.forbidden [(2,49),(0,320),(3,516)]),.base (.forbidden [(2,49),(1,320),(3,516)])]
private theorem ok4704 : sourceBatch canon pool i pins db 4704 t4704=true := by decide +kernel
theorem src4712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4712 := sourceExtend h (src4704 h) ok4704
private def t4712 : Array Src := #[.base (.forbidden [(2,49),(3,320),(0,516)]),.base (.forbidden [(2,49),(3,320),(1,516)]),.base (.forbidden [(3,49),(0,320),(1,516)]),.base (.forbidden [(3,49),(0,320),(2,516)]),.base (.forbidden [(3,49),(1,320),(0,516)]),.base (.forbidden [(3,49),(1,320),(2,516)]),.base (.forbidden [(3,49),(2,320),(0,516)]),.base (.forbidden [(3,49),(2,320),(1,516)])]
private theorem ok4712 : sourceBatch canon pool i pins db 4712 t4712=true := by decide +kernel
theorem src4720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4720 := sourceExtend h (src4712 h) ok4712
private def t4720 : Array Src := #[.base (.forbidden [(0,49),(1,320),(2,520)]),.base (.forbidden [(0,49),(2,320),(3,520)]),.base (.forbidden [(0,49),(3,320),(2,520)]),.base (.forbidden [(1,49),(0,320),(2,520)]),.base (.forbidden [(1,49),(2,320),(0,520)]),.base (.forbidden [(1,49),(3,320),(0,520)]),.base (.forbidden [(1,49),(3,320),(2,520)]),.base (.forbidden [(2,49),(0,320),(3,520)])]
private theorem ok4720 : sourceBatch canon pool i pins db 4720 t4720=true := by decide +kernel
theorem src4728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4728 := sourceExtend h (src4720 h) ok4720
private def t4728 : Array Src := #[.base (.forbidden [(2,49),(1,320),(0,520)]),.base (.forbidden [(2,49),(1,320),(3,520)]),.base (.forbidden [(2,49),(3,320),(0,520)]),.base (.forbidden [(2,49),(3,320),(1,520)]),.base (.forbidden [(3,49),(0,320),(1,520)]),.base (.forbidden [(3,49),(0,320),(2,520)]),.base (.forbidden [(3,49),(1,320),(0,520)]),.base (.forbidden [(3,49),(1,320),(2,520)])]
private theorem ok4728 : sourceBatch canon pool i pins db 4728 t4728=true := by decide +kernel
theorem src4736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4736 := sourceExtend h (src4728 h) ok4728
end FiveSorted
