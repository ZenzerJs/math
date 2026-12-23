import FourPaschPin00Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin00t0 : Array Tag := #[.covering 4 [1, 2, 3],.covering 6 [0],.covering 6 [1],.covering 6 [2],.covering 6 [3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 65 513,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 72 136,.sameRow 0 72 264]
private theorem FourPaschPin00pass0 : chunk FourPaschPin00.db FourPaschPin00Pins 0 FourPaschPin00t0 = true := by decide +kernel
theorem FourPaschPin00Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin00pass0
private def FourPaschPin00t18 : Array Tag := #[.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 129 513,.sameRow 0 132 260,.sameRow 0 136 264,.sameRow 0 160 288,.sameRow 0 257 513,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 18 514,.sameRow 1 25 129,.sameRow 1 25 136,.sameRow 1 52 68,.sameRow 1 65 129,.sameRow 1 65 257,.sameRow 1 66 514,.sameRow 1 68 132]
private theorem FourPaschPin00pass18 : chunk FourPaschPin00.db FourPaschPin00Pins 18 FourPaschPin00t18 = true := by decide +kernel
theorem FourPaschPin00Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 36 :=
  appendChunk h hs (FourPaschPin00Prefix18 h hs) FourPaschPin00pass18
private def FourPaschPin00t36 : Array Tag := #[.sameRow 1 68 260,.sameRow 1 72 136,.sameRow 1 72 264,.sameRow 1 80 144,.sameRow 1 80 272,.sameRow 1 96 160,.sameRow 1 96 288,.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 260,.sameRow 1 136 264,.sameRow 1 144 272,.sameRow 1 160 288,.sameRow 1 258 514,.sameRow 1 514 528,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768]
private theorem FourPaschPin00pass36 : chunk FourPaschPin00.db FourPaschPin00Pins 36 FourPaschPin00t36 = true := by decide +kernel
theorem FourPaschPin00Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 54 :=
  appendChunk h hs (FourPaschPin00Prefix36 h hs) FourPaschPin00pass36
private def FourPaschPin00t54 : Array Tag := #[.sameRow 2 18 130,.sameRow 2 25 264,.sameRow 2 52 516,.sameRow 2 65 129,.sameRow 2 65 257,.sameRow 2 66 258,.sameRow 2 68 516,.sameRow 2 72 136,.sameRow 2 80 272,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 516,.sameRow 2 136 264,.sameRow 2 144 272,.sameRow 2 260 516,.sameRow 2 516 528,.sameRow 2 516 576,.sameRow 2 516 640]
private theorem FourPaschPin00pass54 : chunk FourPaschPin00.db FourPaschPin00Pins 54 FourPaschPin00t54 = true := by decide +kernel
theorem FourPaschPin00Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 72 :=
  appendChunk h hs (FourPaschPin00Prefix54 h hs) FourPaschPin00pass54
private def FourPaschPin00t72 : Array Tag := #[.sameRow 2 516 768,.sameRow 3 25 520,.sameRow 3 52 132,.sameRow 3 65 129,.sameRow 3 65 257,.sameRow 3 68 132,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 72 520,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 160,.sameRow 3 96 288,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 132 260]
private theorem FourPaschPin00pass72 : chunk FourPaschPin00.db FourPaschPin00Pins 72 FourPaschPin00t72 = true := by decide +kernel
theorem FourPaschPin00Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 90 :=
  appendChunk h hs (FourPaschPin00Prefix72 h hs) FourPaschPin00pass72
private def FourPaschPin00t90 : Array Tag := #[.sameRow 3 136 520,.sameRow 3 144 272,.sameRow 3 160 288,.sameRow 3 264 520,.sameRow 3 520 528,.sameRow 3 520 576,.sameRow 3 520 640,.sameRow 3 520 768,.sameBlock 0 1 68,.sameBlock 0 1 72,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260]
private theorem FourPaschPin00pass90 : chunk FourPaschPin00.db FourPaschPin00Pins 90 FourPaschPin00t90 = true := by decide +kernel
theorem FourPaschPin00Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 108 :=
  appendChunk h hs (FourPaschPin00Prefix90 h hs) FourPaschPin00pass90
private def FourPaschPin00t108 : Array Tag := #[.sameBlock 0 1 264,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 2 66,.sameBlock 0 2 96,.sameBlock 0 2 136,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 130]
private theorem FourPaschPin00pass108 : chunk FourPaschPin00.db FourPaschPin00Pins 108 FourPaschPin00t108 = true := by decide +kernel
theorem FourPaschPin00Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 126 :=
  appendChunk h hs (FourPaschPin00Prefix108 h hs) FourPaschPin00pass108
private def FourPaschPin00t126 : Array Tag := #[.sameBlock 0 3 132,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 320,.sameBlock 1 2 65,.sameBlock 1 2 72,.sameBlock 1 2 80,.sameBlock 1 2 96,.sameBlock 1 2 129,.sameBlock 1 2 136,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 288,.sameBlock 1 2 320]
private theorem FourPaschPin00pass126 : chunk FourPaschPin00.db FourPaschPin00Pins 126 FourPaschPin00t126 = true := by decide +kernel
theorem FourPaschPin00Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 144 :=
  appendChunk h hs (FourPaschPin00Prefix126 h hs) FourPaschPin00pass126
private def FourPaschPin00t144 : Array Tag := #[.sameBlock 1 3 65,.sameBlock 1 3 68,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 260,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 2 3 66,.sameBlock 2 3 129,.sameBlock 2 3 130,.sameBlock 2 3 144,.sameBlock 2 3 160,.sameBlock 2 3 192,.sameBlock 2 3 257,.sameBlock 2 3 258]
private theorem FourPaschPin00pass144 : chunk FourPaschPin00.db FourPaschPin00Pins 144 FourPaschPin00t144 = true := by decide +kernel
theorem FourPaschPin00Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 162 :=
  appendChunk h hs (FourPaschPin00Prefix144 h hs) FourPaschPin00pass144
private def FourPaschPin00t162 : Array Tag := #[.sameBlock 2 3 272,.sameBlock 2 3 288,.forbidden [(0,144),(2,320),(3,520)],.forbidden [(0,320),(1,144),(3,520)],.forbidden [(1,144),(2,320),(3,520)],.forbidden [(0,320),(2,144),(3,520)],.forbidden [(1,320),(2,144),(3,520)],.forbidden [(0,320),(1,129),(3,520)],.forbidden [(1,129),(2,320),(3,520)],.forbidden [(0,320),(2,129),(3,520)],.forbidden [(1,320),(2,129),(3,520)],.forbidden [(0,160),(2,516),(3,320)],.forbidden [(0,320),(1,160),(2,516)],.forbidden [(1,160),(2,516),(3,320)],.forbidden [(0,320),(2,516),(3,160)],.forbidden [(1,320),(2,516),(3,160)],.forbidden [(0,72),(1,272),(3,160)],.forbidden [(0,160),(1,72),(3,272)]]
private theorem FourPaschPin00pass162 : chunk FourPaschPin00.db FourPaschPin00Pins 162 FourPaschPin00t162 = true := by decide +kernel
theorem FourPaschPin00Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 180 :=
  appendChunk h hs (FourPaschPin00Prefix162 h hs) FourPaschPin00pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
