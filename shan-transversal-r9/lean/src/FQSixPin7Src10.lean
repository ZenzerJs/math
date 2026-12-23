import FQSixPin7Src9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t640 : Array Src := #[.base (.forbidden [(0,258),(1,48),(2,640)]),.base (.forbidden [(0,258),(2,640),(3,48)]),.base (.forbidden [(0,48),(1,514),(2,260)]),.base (.forbidden [(0,260),(1,514),(2,48)]),.base (.forbidden [(0,260),(1,514),(3,48)]),.base (.forbidden [(1,514),(2,260),(3,48)]),.base (.forbidden [(0,48),(1,260),(2,640)]),.base (.forbidden [(0,260),(1,48),(2,640)])]
private theorem ok640 : sourceBatch canon pool i pins db 640 t640=true := by decide +kernel
theorem src648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 648 := sourceExtend h (src640 h) ok640
private def t648 : Array Src := #[.base (.forbidden [(0,260),(2,640),(3,48)]),.base (.forbidden [(1,260),(2,640),(3,48)]),.base (.forbidden [(0,513),(1,48),(2,264)]),.base (.forbidden [(0,513),(1,264),(2,48)]),.base (.forbidden [(0,513),(1,264),(3,48)]),.base (.forbidden [(0,513),(2,264),(3,48)]),.base (.forbidden [(0,48),(1,264),(2,640)]),.base (.forbidden [(0,264),(1,48),(2,640)])]
private theorem ok648 : sourceBatch canon pool i pins db 648 t648=true := by decide +kernel
theorem src656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 656 := sourceExtend h (src648 h) ok648
private def t656 : Array Src := #[.base (.forbidden [(0,264),(2,640),(3,48)]),.base (.forbidden [(0,513),(1,384),(2,48)]),.base (.forbidden [(0,513),(1,384),(3,48)]),.base (.forbidden [(0,384),(1,514),(2,48)]),.base (.forbidden [(0,384),(1,514),(3,48)]),.base (.forbidden [(0,70),(2,264),(3,129)]),.base (.forbidden [(0,264),(1,129),(2,70)]),.base (.forbidden [(0,70),(1,129),(2,272)])]
private theorem ok656 : sourceBatch canon pool i pins db 656 t656=true := by decide +kernel
theorem src664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 664 := sourceExtend h (src656 h) ok656
private def t664 : Array Src := #[.base (.forbidden [(0,272),(2,70),(3,129)]),.base (.forbidden [(0,70),(1,129),(3,768)]),.base (.forbidden [(1,129),(2,70),(3,768)]),.base (.forbidden [(0,70),(2,257),(3,136)]),.base (.forbidden [(0,513),(1,136),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,136)]),.base (.forbidden [(0,513),(1,136),(3,70)]),.base (.forbidden [(0,70),(1,136),(3,768)])]
private theorem ok664 : sourceBatch canon pool i pins db 664 t664=true := by decide +kernel
theorem src672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 672 := sourceExtend h (src664 h) ok664
private def t672 : Array Src := #[.base (.forbidden [(0,136),(2,70),(3,768)]),.base (.forbidden [(0,513),(1,144),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,144)]),.base (.forbidden [(0,513),(1,144),(3,70)]),.base (.forbidden [(0,70),(1,144),(3,768)]),.base (.forbidden [(0,144),(2,70),(3,768)]),.base (.forbidden [(0,513),(1,160),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,160)])]
private theorem ok672 : sourceBatch canon pool i pins db 672 t672=true := by decide +kernel
theorem src680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 680 := sourceExtend h (src672 h) ok672
private def t680 : Array Src := #[.base (.forbidden [(0,513),(1,160),(3,70)]),.base (.forbidden [(0,70),(1,160),(3,768)]),.base (.forbidden [(0,160),(2,70),(3,768)]),.base (.forbidden [(0,70),(1,257),(2,640)]),.base (.forbidden [(1,257),(2,640),(3,70)]),.base (.forbidden [(0,513),(1,264),(2,70)]),.base (.forbidden [(0,513),(1,264),(3,70)]),.base (.forbidden [(0,513),(2,264),(3,70)])]
private theorem ok680 : sourceBatch canon pool i pins db 680 t680=true := by decide +kernel
theorem src688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 688 := sourceExtend h (src680 h) ok680
private def t688 : Array Src := #[.base (.forbidden [(0,70),(1,264),(2,640)]),.base (.forbidden [(0,513),(1,272),(2,70)]),.base (.forbidden [(0,513),(1,272),(3,70)]),.base (.forbidden [(0,513),(2,272),(3,70)]),.base (.forbidden [(0,70),(1,272),(2,640)]),.base (.forbidden [(0,272),(2,640),(3,70)]),.base (.forbidden [(0,513),(1,288),(2,70)]),.base (.forbidden [(0,513),(1,288),(3,70)])]
private theorem ok688 : sourceBatch canon pool i pins db 688 t688=true := by decide +kernel
theorem src696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 696 := sourceExtend h (src688 h) ok688
private def t696 : Array Src := #[.base (.forbidden [(0,70),(1,288),(2,640)]),.base (.forbidden [(0,288),(2,640),(3,70)]),.base (.forbidden [(0,513),(1,384),(2,70)]),.base (.forbidden [(0,513),(1,384),(3,70)]),.base (.forbidden [(1,73),(2,260),(3,130)]),.base (.forbidden [(1,272),(2,73),(3,130)]),.base (.forbidden [(0,130),(1,73),(3,768)]),.base (.forbidden [(1,73),(2,258),(3,132)])]
private theorem ok696 : sourceBatch canon pool i pins db 696 t696=true := by decide +kernel
theorem src704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 704 := sourceExtend h (src696 h) ok696
end FQSixPin7
