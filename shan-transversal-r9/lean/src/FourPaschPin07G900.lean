import FourPaschPin07G720

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin07t900 : Array Tag := #[.forbidden [(0,513),(1,288),(2,66),(3,144)],.forbidden [(0,513),(1,144),(2,288),(3,66)],.forbidden [(0,320),(1,25),(2,640)],.forbidden [(0,320),(2,640),(3,25)],.forbidden [(0,12),(1,576),(2,288),(3,129)],.forbidden [(0,513),(1,12),(2,272),(3,130)],.forbidden [(0,513),(1,272),(2,96),(3,130)],.forbidden [(0,513),(1,130),(2,272),(3,96)],.forbidden [(0,513),(1,288),(2,68),(3,136)],.forbidden [(0,513),(1,136),(2,288),(3,68)],.forbidden [(0,320),(1,52),(2,640)],.forbidden [(0,320),(2,640),(3,52)],.forbidden [(0,52),(2,65),(3,768)],.forbidden [(1,52),(2,65),(3,768)],.forbidden [(0,72),(1,33),(2,272),(3,130)],.forbidden [(0,18),(1,136),(2,68),(3,768)],.forbidden [(0,513),(1,12),(2,258),(3,144)],.forbidden [(0,513),(1,258),(2,12),(3,144)]]
private theorem FourPaschPin07pass900 : chunk FourPaschPin07.db FourPaschPin07Pins 900 FourPaschPin07t900 = true := by decide +kernel
theorem FourPaschPin07Prefix918 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 918 :=
  appendChunk h hs (FourPaschPin07Prefix900 h hs) FourPaschPin07pass900
private def FourPaschPin07t918 : Array Tag := #[.forbidden [(0,513),(1,144),(2,258),(3,12)],.given (0,513),.given (1,576),.given (2,640),.given (3,768)]
private theorem FourPaschPin07pass918 : chunk FourPaschPin07.db FourPaschPin07Pins 918 FourPaschPin07t918 = true := by decide +kernel
theorem FourPaschPin07Prefix923 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 923 :=
  appendChunk h hs (FourPaschPin07Prefix918 h hs) FourPaschPin07pass918
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
