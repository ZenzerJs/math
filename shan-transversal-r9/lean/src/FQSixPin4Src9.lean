import FQSixPin4Src8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t576 : Array Src := #[.base (.forbidden [(0,132),(1,514),(2,288)]),.base (.forbidden [(0,132),(1,514),(3,288)]),.base (.forbidden [(0,288),(1,514),(2,132)]),.base (.forbidden [(1,514),(2,132),(3,288)]),.base (.forbidden [(0,132),(1,288),(2,528)]),.base (.forbidden [(0,288),(1,132),(2,528)]),.base (.forbidden [(1,132),(2,528),(3,288)]),.base (.forbidden [(0,513),(1,132),(2,320)])]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 584 := sourceExtend h (src576 h) ok576
private def t584 : Array Src := #[.base (.forbidden [(0,513),(1,132),(3,320)]),.base (.forbidden [(0,513),(1,320),(2,132)]),.base (.forbidden [(0,513),(2,132),(3,320)]),.base (.forbidden [(0,132),(1,320),(2,528)]),.base (.forbidden [(0,132),(2,528),(3,320)]),.base (.forbidden [(0,320),(1,132),(2,528)]),.base (.forbidden [(0,136),(2,528),(3,257)]),.base (.forbidden [(1,136),(2,528),(3,257)])]
private theorem ok584 : sourceBatch canon pool i pins db 584 t584=true := by decide +kernel
theorem src592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 592 := sourceExtend h (src584 h) ok584
private def t592 : Array Src := #[.base (.forbidden [(0,136),(2,528),(3,258)]),.base (.forbidden [(1,136),(2,528),(3,258)]),.base (.forbidden [(0,513),(1,136),(3,272)]),.base (.forbidden [(0,513),(1,272),(2,136)]),.base (.forbidden [(0,513),(2,136),(3,272)]),.base (.forbidden [(0,136),(1,514),(3,272)]),.base (.forbidden [(0,272),(1,514),(2,136)]),.base (.forbidden [(0,513),(1,136),(2,288)])]
private theorem ok592 : sourceBatch canon pool i pins db 592 t592=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src592 h) ok592
private def t600 : Array Src := #[.base (.forbidden [(0,513),(1,136),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,136)]),.base (.forbidden [(0,513),(2,136),(3,288)]),.base (.forbidden [(0,136),(1,288),(2,528)]),.base (.forbidden [(0,136),(2,528),(3,288)]),.base (.forbidden [(0,288),(1,136),(2,528)]),.base (.forbidden [(0,136),(1,514),(2,320)]),.base (.forbidden [(0,136),(1,514),(3,320)])]
private theorem ok600 : sourceBatch canon pool i pins db 600 t600=true := by decide +kernel
theorem src608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 608 := sourceExtend h (src600 h) ok600
private def t608 : Array Src := #[.base (.forbidden [(0,320),(1,514),(2,136)]),.base (.forbidden [(1,514),(2,136),(3,320)]),.base (.forbidden [(0,136),(1,320),(2,528)]),.base (.forbidden [(0,320),(1,136),(2,528)]),.base (.forbidden [(1,136),(2,528),(3,320)]),.base (.forbidden [(0,513),(1,144),(2,260)]),.base (.forbidden [(0,513),(1,144),(3,260)]),.base (.forbidden [(0,144),(1,514),(2,260)])]
private theorem ok608 : sourceBatch canon pool i pins db 608 t608=true := by decide +kernel
theorem src616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 616 := sourceExtend h (src608 h) ok608
private def t616 : Array Src := #[.base (.forbidden [(0,144),(1,514),(3,260)]),.base (.forbidden [(0,513),(1,144),(2,264)]),.base (.forbidden [(0,513),(1,144),(3,264)]),.base (.forbidden [(0,144),(1,514),(2,264)]),.base (.forbidden [(0,144),(1,514),(3,264)]),.base (.forbidden [(0,513),(1,144),(2,288)]),.base (.forbidden [(0,513),(1,144),(3,288)]),.base (.forbidden [(0,144),(1,514),(2,288)])]
private theorem ok616 : sourceBatch canon pool i pins db 616 t616=true := by decide +kernel
theorem src624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 624 := sourceExtend h (src616 h) ok616
private def t624 : Array Src := #[.base (.forbidden [(0,144),(1,514),(3,288)]),.base (.forbidden [(0,513),(1,144),(2,320)]),.base (.forbidden [(0,513),(1,144),(3,320)]),.base (.forbidden [(0,144),(1,514),(2,320)]),.base (.forbidden [(0,144),(1,514),(3,320)]),.base (.forbidden [(0,160),(1,514),(3,257)]),.base (.forbidden [(1,514),(2,160),(3,257)]),.base (.forbidden [(1,160),(2,528),(3,257)])]
private theorem ok624 : sourceBatch canon pool i pins db 624 t624=true := by decide +kernel
theorem src632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 632 := sourceExtend h (src624 h) ok624
private def t632 : Array Src := #[.base (.forbidden [(0,513),(1,160),(3,258)]),.base (.forbidden [(0,513),(2,160),(3,258)]),.base (.forbidden [(0,160),(2,528),(3,258)]),.base (.forbidden [(0,160),(1,514),(3,260)]),.base (.forbidden [(1,514),(2,160),(3,260)]),.base (.forbidden [(1,160),(2,528),(3,260)]),.base (.forbidden [(0,513),(1,160),(3,264)]),.base (.forbidden [(0,513),(2,160),(3,264)])]
private theorem ok632 : sourceBatch canon pool i pins db 632 t632=true := by decide +kernel
theorem src640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 640 := sourceExtend h (src632 h) ok632
end FQSixPin4
