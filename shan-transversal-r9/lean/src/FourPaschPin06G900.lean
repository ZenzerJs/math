import FourPaschPin06G720

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin06t900 : Array Tag := #[.forbidden [(0,513),(1,258),(3,72)],.forbidden [(0,513),(2,258),(3,72)],.forbidden [(0,513),(1,72),(2,384)],.forbidden [(0,513),(1,384),(3,72)],.forbidden [(0,513),(2,384),(3,72)],.forbidden [(0,384),(1,544),(2,18),(3,65)],.forbidden [(0,72),(1,544),(2,18),(3,260)],.forbidden [(0,72),(1,544),(2,260),(3,18)],.forbidden [(0,513),(1,132),(2,272)],.forbidden [(0,513),(1,132),(3,272)],.forbidden [(0,513),(1,272),(2,132)],.forbidden [(0,513),(2,132),(3,272)],.forbidden [(0,513),(1,18),(2,384),(3,96)],.forbidden [(0,513),(1,384),(2,18),(3,96)],.forbidden [(0,513),(1,136),(2,18),(3,260)],.forbidden [(0,513),(1,136),(2,260),(3,18)],.forbidden [(0,130),(1,65),(2,288),(3,12)],.forbidden [(0,12),(1,65),(2,288),(3,640)]]
private theorem FourPaschPin06pass900 : chunk FourPaschPin06.db FourPaschPin06Pins 900 FourPaschPin06t900 = true := by decide +kernel
theorem FourPaschPin06Prefix918 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 918 :=
  appendChunk h hs (FourPaschPin06Prefix900 h hs) FourPaschPin06pass900
private def FourPaschPin06t918 : Array Tag := #[.forbidden [(0,288),(1,65),(2,12),(3,640)],.forbidden [(0,66),(2,136),(3,257)],.forbidden [(0,80),(1,544),(2,258),(3,12)],.forbidden [(0,66),(1,136),(2,272),(3,33)],.forbidden [(0,80),(1,544),(2,129),(3,258)],.forbidden [(0,272),(1,65),(3,640)],.forbidden [(1,65),(2,272),(3,640)],.forbidden [(0,144),(1,65),(2,288),(3,12)],.forbidden [(0,12),(1,544),(2,130),(3,65)],.forbidden [(0,513),(1,66),(2,12),(3,272)],.forbidden [(0,513),(1,66),(2,272),(3,12)],.forbidden [(0,513),(1,68),(2,264),(3,18)],.forbidden [(0,144),(1,320),(3,7)],.forbidden [(0,18),(1,72),(2,260),(3,640)],.forbidden [(0,72),(1,18),(2,260),(3,640)],.forbidden [(0,96),(1,18),(2,257),(3,640)],.forbidden [(0,96),(1,257),(2,18),(3,640)],.forbidden [(0,66),(1,544),(2,144),(3,257)]]
private theorem FourPaschPin06pass918 : chunk FourPaschPin06.db FourPaschPin06Pins 918 FourPaschPin06t918 = true := by decide +kernel
theorem FourPaschPin06Prefix936 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 936 :=
  appendChunk h hs (FourPaschPin06Prefix918 h hs) FourPaschPin06pass918
private def FourPaschPin06t936 : Array Tag := #[.forbidden [(0,136),(1,65),(2,18),(3,260)],.forbidden [(0,136),(1,544),(2,260),(3,65)],.forbidden [(0,258),(1,544),(2,25)],.forbidden [(1,544),(2,25),(3,258)],.forbidden [(1,544),(2,258),(3,25)],.forbidden [(0,384),(1,544),(2,25)],.forbidden [(1,544),(2,384),(3,25)],.forbidden [(0,513),(1,66),(2,384)],.forbidden [(0,513),(1,384),(3,66)],.forbidden [(0,513),(1,80),(2,258),(3,12)],.forbidden [(0,513),(1,72),(2,132),(3,288)],.forbidden [(0,513),(1,18),(2,160),(3,260)],.forbidden [(0,513),(1,260),(2,160),(3,18)],.forbidden [(0,513),(1,80),(2,130),(3,288)],.forbidden [(0,513),(1,66),(2,12),(3,288)],.forbidden [(0,320),(1,25),(3,640)],.forbidden [(0,320),(2,25),(3,640)],.forbidden [(1,320),(2,25),(3,640)]]
private theorem FourPaschPin06pass936 : chunk FourPaschPin06.db FourPaschPin06Pins 936 FourPaschPin06t936 = true := by decide +kernel
theorem FourPaschPin06Prefix954 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 954 :=
  appendChunk h hs (FourPaschPin06Prefix936 h hs) FourPaschPin06pass936
private def FourPaschPin06t954 : Array Tag := #[.forbidden [(0,66),(1,132),(3,25)],.forbidden [(0,513),(1,130),(2,12),(3,272)],.forbidden [(0,68),(1,544),(2,136),(3,257)],.forbidden [(0,272),(1,130),(2,576),(3,33)],.forbidden [(0,384),(1,544),(2,12),(3,65)],.forbidden [(0,513),(1,68),(2,18),(3,288)],.forbidden [(0,52),(1,320),(3,640)],.forbidden [(0,320),(2,52),(3,640)],.forbidden [(1,320),(2,52),(3,640)],.forbidden [(0,68),(1,544),(2,18),(3,264)],.forbidden [(0,68),(1,544),(2,264),(3,18)],.forbidden [(0,18),(1,544),(2,132),(3,65)],.forbidden [(0,132),(1,544),(2,18),(3,65)],.forbidden [(0,132),(1,544),(2,264),(3,65)],.forbidden [(0,513),(1,144),(2,12),(3,258)],.forbidden [(0,513),(1,144),(2,258),(3,12)],.given (0,513),.given (1,544)]
private theorem FourPaschPin06pass954 : chunk FourPaschPin06.db FourPaschPin06Pins 954 FourPaschPin06t954 = true := by decide +kernel
theorem FourPaschPin06Prefix972 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 972 :=
  appendChunk h hs (FourPaschPin06Prefix954 h hs) FourPaschPin06pass954
private def FourPaschPin06t972 : Array Tag := #[.given (2,576),.given (3,640)]
private theorem FourPaschPin06pass972 : chunk FourPaschPin06.db FourPaschPin06Pins 972 FourPaschPin06t972 = true := by decide +kernel
theorem FourPaschPin06Prefix974 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 974 :=
  appendChunk h hs (FourPaschPin06Prefix972 h hs) FourPaschPin06pass972
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
