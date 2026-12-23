import FiveSortedSrc71

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4608 : Array Src := #[.base (.forbidden [(3,49),(2,260),(0,514)]),.base (.forbidden [(3,49),(2,260),(1,514)]),.base (.forbidden [(0,49),(1,260),(2,520)]),.base (.forbidden [(0,49),(3,260),(2,520)]),.base (.forbidden [(1,49),(0,260),(2,520)]),.base (.forbidden [(1,49),(2,260),(3,520)]),.base (.forbidden [(1,49),(3,260),(2,520)]),.base (.forbidden [(2,49),(3,260),(1,520)])]
private theorem ok4608 : sourceBatch canon pool i pins db 4608 t4608=true := by decide +kernel
theorem src4616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4616 := sourceExtend h (src4608 h) ok4608
private def t4616 : Array Src := #[.base (.forbidden [(3,49),(0,260),(1,520)]),.base (.forbidden [(3,49),(0,260),(2,520)]),.base (.forbidden [(3,49),(1,260),(0,520)]),.base (.forbidden [(3,49),(1,260),(2,520)]),.base (.forbidden [(3,49),(2,260),(0,520)]),.base (.forbidden [(3,49),(2,260),(1,520)]),.base (.forbidden [(0,49),(3,260),(2,576)]),.base (.forbidden [(1,49),(0,260),(2,576)])]
private theorem ok4616 : sourceBatch canon pool i pins db 4616 t4616=true := by decide +kernel
theorem src4624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4624 := sourceExtend h (src4616 h) ok4616
private def t4624 : Array Src := #[.base (.forbidden [(1,49),(0,260),(3,576)]),.base (.forbidden [(1,49),(2,260),(3,576)]),.base (.forbidden [(1,49),(3,260),(0,576)]),.base (.forbidden [(1,49),(3,260),(2,576)]),.base (.forbidden [(2,49),(0,260),(3,576)]),.base (.forbidden [(2,49),(1,260),(0,576)]),.base (.forbidden [(2,49),(3,260),(0,576)]),.base (.forbidden [(2,49),(3,260),(1,576)])]
private theorem ok4624 : sourceBatch canon pool i pins db 4624 t4624=true := by decide +kernel
theorem src4632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4632 := sourceExtend h (src4624 h) ok4624
private def t4632 : Array Src := #[.base (.forbidden [(3,49),(0,260),(1,576)]),.base (.forbidden [(3,49),(0,260),(2,576)]),.base (.forbidden [(3,49),(1,260),(0,576)]),.base (.forbidden [(3,49),(1,260),(2,576)]),.base (.forbidden [(3,49),(2,260),(0,576)]),.base (.forbidden [(3,49),(2,260),(1,576)]),.base (.forbidden [(0,49),(1,260),(3,640)]),.base (.forbidden [(0,49),(2,260),(3,640)])]
private theorem ok4632 : sourceBatch canon pool i pins db 4632 t4632=true := by decide +kernel
theorem src4640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4640 := sourceExtend h (src4632 h) ok4632
private def t4640 : Array Src := #[.base (.forbidden [(1,49),(0,260),(3,640)]),.base (.forbidden [(1,49),(2,260),(3,640)]),.base (.forbidden [(2,49),(0,260),(3,640)]),.base (.forbidden [(2,49),(1,260),(3,640)]),.base (.forbidden [(0,49),(3,264),(1,514)]),.base (.forbidden [(0,49),(3,264),(2,514)]),.base (.forbidden [(1,49),(0,264),(3,514)]),.base (.forbidden [(1,49),(3,264),(0,514)])]
private theorem ok4640 : sourceBatch canon pool i pins db 4640 t4640=true := by decide +kernel
theorem src4648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4648 := sourceExtend h (src4640 h) ok4640
private def t4648 : Array Src := #[.base (.forbidden [(3,49),(0,264),(1,514)]),.base (.forbidden [(3,49),(0,264),(2,514)]),.base (.forbidden [(3,49),(1,264),(0,514)]),.base (.forbidden [(3,49),(1,264),(2,514)]),.base (.forbidden [(3,49),(2,264),(1,514)]),.base (.forbidden [(0,49),(1,264),(2,516)]),.base (.forbidden [(1,49),(3,264),(2,516)]),.base (.forbidden [(2,49),(1,264),(3,516)])]
private theorem ok4648 : sourceBatch canon pool i pins db 4648 t4648=true := by decide +kernel
theorem src4656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4656 := sourceExtend h (src4648 h) ok4648
private def t4656 : Array Src := #[.base (.forbidden [(2,49),(3,264),(1,516)]),.base (.forbidden [(3,49),(0,264),(1,516)]),.base (.forbidden [(3,49),(0,264),(2,516)]),.base (.forbidden [(3,49),(1,264),(0,516)]),.base (.forbidden [(3,49),(1,264),(2,516)]),.base (.forbidden [(3,49),(2,264),(1,516)]),.base (.forbidden [(0,49),(2,264),(1,576)]),.base (.forbidden [(0,49),(2,264),(3,576)])]
private theorem ok4656 : sourceBatch canon pool i pins db 4656 t4656=true := by decide +kernel
theorem src4664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4664 := sourceExtend h (src4656 h) ok4656
private def t4664 : Array Src := #[.base (.forbidden [(0,49),(3,264),(2,576)]),.base (.forbidden [(1,49),(0,264),(2,576)]),.base (.forbidden [(1,49),(2,264),(0,576)]),.base (.forbidden [(1,49),(2,264),(3,576)]),.base (.forbidden [(1,49),(3,264),(0,576)]),.base (.forbidden [(1,49),(3,264),(2,576)]),.base (.forbidden [(2,49),(0,264),(1,576)]),.base (.forbidden [(2,49),(0,264),(3,576)])]
private theorem ok4664 : sourceBatch canon pool i pins db 4664 t4664=true := by decide +kernel
theorem src4672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4672 := sourceExtend h (src4664 h) ok4664
end FiveSorted
