import FQSixPin7Src12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t832 : Array Src := #[.base (.forbidden [(0,513),(1,384),(3,96)]),.base (.forbidden [(0,384),(1,514),(2,96)]),.base (.forbidden [(0,384),(1,514),(3,96)]),.base (.forbidden [(0,288),(1,514),(3,129)]),.base (.forbidden [(1,514),(2,288),(3,129)]),.base (.forbidden [(0,320),(1,514),(3,129)]),.base (.forbidden [(1,514),(2,320),(3,129)]),.base (.forbidden [(0,513),(1,288),(3,130)])]
private theorem ok832 : sourceBatch canon pool i pins db 832 t832=true := by decide +kernel
theorem src840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 840 := sourceExtend h (src832 h) ok832
private def t840 : Array Src := #[.base (.forbidden [(0,513),(2,288),(3,130)]),.base (.forbidden [(0,513),(1,320),(3,130)]),.base (.forbidden [(0,513),(2,320),(3,130)]),.base (.forbidden [(0,513),(1,132),(2,272)]),.base (.forbidden [(0,513),(1,272),(3,132)]),.base (.forbidden [(0,513),(2,272),(3,132)]),.base (.forbidden [(0,132),(1,514),(2,272)]),.base (.forbidden [(0,272),(1,514),(3,132)])]
private theorem ok840 : sourceBatch canon pool i pins db 840 t840=true := by decide +kernel
theorem src848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 848 := sourceExtend h (src840 h) ok840
private def t848 : Array Src := #[.base (.forbidden [(0,132),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(3,132)]),.base (.forbidden [(1,514),(2,288),(3,132)]),.base (.forbidden [(0,513),(1,132),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,132)]),.base (.forbidden [(0,513),(2,320),(3,132)]),.base (.forbidden [(0,513),(1,136),(2,272)]),.base (.forbidden [(0,513),(1,272),(3,136)])]
private theorem ok848 : sourceBatch canon pool i pins db 848 t848=true := by decide +kernel
theorem src856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 856 := sourceExtend h (src848 h) ok848
private def t856 : Array Src := #[.base (.forbidden [(0,513),(2,272),(3,136)]),.base (.forbidden [(0,136),(1,514),(2,272)]),.base (.forbidden [(0,272),(1,514),(3,136)]),.base (.forbidden [(0,513),(1,136),(2,288)]),.base (.forbidden [(0,513),(1,288),(3,136)]),.base (.forbidden [(0,513),(2,288),(3,136)]),.base (.forbidden [(0,136),(1,514),(2,320)]),.base (.forbidden [(0,320),(1,514),(3,136)])]
private theorem ok856 : sourceBatch canon pool i pins db 856 t856=true := by decide +kernel
theorem src864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 864 := sourceExtend h (src856 h) ok856
private def t864 : Array Src := #[.base (.forbidden [(1,514),(2,320),(3,136)]),.base (.forbidden [(0,513),(1,144),(2,260)]),.base (.forbidden [(0,513),(1,260),(3,144)]),.base (.forbidden [(0,513),(2,260),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,260)]),.base (.forbidden [(0,260),(1,514),(3,144)]),.base (.forbidden [(0,513),(1,144),(2,264)]),.base (.forbidden [(0,513),(1,264),(3,144)])]
private theorem ok864 : sourceBatch canon pool i pins db 864 t864=true := by decide +kernel
theorem src872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 872 := sourceExtend h (src864 h) ok864
private def t872 : Array Src := #[.base (.forbidden [(0,513),(2,264),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,264)]),.base (.forbidden [(0,264),(1,514),(3,144)]),.base (.forbidden [(0,513),(1,144),(2,288)]),.base (.forbidden [(0,513),(1,288),(3,144)]),.base (.forbidden [(0,513),(2,288),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(3,144)])]
private theorem ok872 : sourceBatch canon pool i pins db 872 t872=true := by decide +kernel
theorem src880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 880 := sourceExtend h (src872 h) ok872
private def t880 : Array Src := #[.base (.forbidden [(0,513),(1,144),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,144)]),.base (.forbidden [(0,513),(2,320),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,320)]),.base (.forbidden [(0,320),(1,514),(3,144)]),.base (.forbidden [(0,160),(1,514),(2,257)]),.base (.forbidden [(1,514),(2,257),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,258)])]
private theorem ok880 : sourceBatch canon pool i pins db 880 t880=true := by decide +kernel
theorem src888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 888 := sourceExtend h (src880 h) ok880
private def t888 : Array Src := #[.base (.forbidden [(0,513),(2,258),(3,160)]),.base (.forbidden [(0,160),(1,514),(2,260)]),.base (.forbidden [(0,260),(1,514),(3,160)]),.base (.forbidden [(1,514),(2,260),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,264)]),.base (.forbidden [(0,513),(1,264),(3,160)]),.base (.forbidden [(0,513),(2,264),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,272)])]
private theorem ok888 : sourceBatch canon pool i pins db 888 t888=true := by decide +kernel
theorem src896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 896 := sourceExtend h (src888 h) ok888
end FQSixPin7
