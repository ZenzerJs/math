import FQSixPin4Src9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t640 : Array Src := #[.base (.forbidden [(0,160),(2,528),(3,264)]),.base (.forbidden [(0,513),(1,160),(3,272)]),.base (.forbidden [(0,513),(2,160),(3,272)]),.base (.forbidden [(0,160),(1,514),(3,272)]),.base (.forbidden [(0,513),(1,160),(3,320)]),.base (.forbidden [(0,513),(1,320),(2,160)]),.base (.forbidden [(0,513),(2,160),(3,320)]),.base (.forbidden [(0,160),(1,514),(2,320)])]
private theorem ok640 : sourceBatch canon pool i pins db 640 t640=true := by decide +kernel
theorem src648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 648 := sourceExtend h (src640 h) ok640
private def t648 : Array Src := #[.base (.forbidden [(0,160),(1,514),(3,320)]),.base (.forbidden [(0,192),(1,514),(3,257)]),.base (.forbidden [(1,514),(2,192),(3,257)]),.base (.forbidden [(1,192),(2,528),(3,257)]),.base (.forbidden [(0,513),(1,192),(3,258)]),.base (.forbidden [(0,513),(2,192),(3,258)]),.base (.forbidden [(0,192),(2,528),(3,258)]),.base (.forbidden [(0,513),(1,192),(3,260)])]
private theorem ok648 : sourceBatch canon pool i pins db 648 t648=true := by decide +kernel
theorem src656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 656 := sourceExtend h (src648 h) ok648
private def t656 : Array Src := #[.base (.forbidden [(0,513),(2,192),(3,260)]),.base (.forbidden [(0,192),(2,528),(3,260)]),.base (.forbidden [(0,192),(1,514),(3,264)]),.base (.forbidden [(1,514),(2,192),(3,264)]),.base (.forbidden [(1,192),(2,528),(3,264)]),.base (.forbidden [(0,513),(1,192),(3,272)]),.base (.forbidden [(0,513),(2,192),(3,272)]),.base (.forbidden [(0,192),(1,514),(3,272)])]
private theorem ok656 : sourceBatch canon pool i pins db 656 t656=true := by decide +kernel
theorem src664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 664 := sourceExtend h (src656 h) ok656
private def t664 : Array Src := #[.base (.forbidden [(0,513),(1,192),(3,288)]),.base (.forbidden [(0,513),(2,192),(3,288)]),.base (.forbidden [(0,192),(1,514),(3,288)]),.base (.given (0,513)),.base (.given (1,514)),.base (.given (2,528)),.base (.given (3,640))]
private theorem ok664 : sourceBatch canon pool i pins db 664 t664=true := by decide +kernel
theorem src671 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 671 := sourceExtend h (src664 h) ok664
end FQSixPin4
