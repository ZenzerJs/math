import FQSixPin7Src13

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t896 : Array Src := #[.base (.forbidden [(0,513),(1,272),(3,160)]),.base (.forbidden [(0,513),(2,272),(3,160)]),.base (.forbidden [(0,160),(1,514),(2,272)]),.base (.forbidden [(0,272),(1,514),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,160)]),.base (.forbidden [(0,513),(2,320),(3,160)]),.base (.forbidden [(0,160),(1,514),(2,320)])]
private theorem ok896 : sourceBatch canon pool i pins db 896 t896=true := by decide +kernel
theorem src904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 904 := sourceExtend h (src896 h) ok896
private def t904 : Array Src := #[.base (.forbidden [(0,320),(1,514),(3,160)]),.base (.forbidden [(0,192),(1,514),(2,257)]),.base (.forbidden [(1,514),(2,257),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,258)]),.base (.forbidden [(0,513),(2,258),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,260)]),.base (.forbidden [(0,513),(1,260),(3,192)]),.base (.forbidden [(0,513),(2,260),(3,192)])]
private theorem ok904 : sourceBatch canon pool i pins db 904 t904=true := by decide +kernel
theorem src912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 912 := sourceExtend h (src904 h) ok904
private def t912 : Array Src := #[.base (.forbidden [(0,192),(1,514),(2,264)]),.base (.forbidden [(0,264),(1,514),(3,192)]),.base (.forbidden [(1,514),(2,264),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,272)]),.base (.forbidden [(0,513),(1,272),(3,192)]),.base (.forbidden [(0,513),(2,272),(3,192)]),.base (.forbidden [(0,272),(1,514),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,288)])]
private theorem ok912 : sourceBatch canon pool i pins db 912 t912=true := by decide +kernel
theorem src920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 920 := sourceExtend h (src912 h) ok912
private def t920 : Array Src := #[.base (.forbidden [(0,513),(1,288),(3,192)]),.base (.forbidden [(0,513),(2,288),(3,192)]),.base (.forbidden [(0,192),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(3,192)]),.base (.given (0,513)),.base (.given (1,514)),.base (.given (2,640)),.base (.given (3,768))]
private theorem ok920 : sourceBatch canon pool i pins db 920 t920=true := by decide +kernel
theorem src928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 928 := sourceExtend h (src920 h) ok920
end FQSixPin7
