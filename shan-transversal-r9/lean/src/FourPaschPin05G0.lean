import FourPaschPin05Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin05t0 : Array Tag := #[.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1, 2],.covering 4 [0, 1, 3],.covering 4 [1, 2, 3],.covering 5 [0, 1, 2],.covering 5 [0, 1, 3],.covering 5 [0, 2, 3],.covering 6 [0],.covering 6 [1],.covering 6 [3],.covering 7 [0]]
private theorem FourPaschPin05pass0 : chunk FourPaschPin05.db FourPaschPin05Pins 0 FourPaschPin05t0 = true := by decide +kernel
theorem FourPaschPin05Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin05pass0
private def FourPaschPin05t18 : Array Tag := #[.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 7 513,.sameRow 0 12 52,.sameRow 0 12 68,.sameRow 0 12 72,.sameRow 0 12 132,.sameRow 0 12 136,.sameRow 0 12 260,.sameRow 0 12 264,.sameRow 0 18 66,.sameRow 0 25 513,.sameRow 0 33 513,.sameRow 0 42 52]
private theorem FourPaschPin05pass18 : chunk FourPaschPin05.db FourPaschPin05Pins 18 FourPaschPin05t18 = true := by decide +kernel
theorem FourPaschPin05Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 36 :=
  appendChunk h hs (FourPaschPin05Prefix18 h hs) FourPaschPin05pass18
private def FourPaschPin05t36 : Array Tag := #[.sameRow 0 42 66,.sameRow 0 42 130,.sameRow 0 42 136,.sameRow 0 42 160,.sameRow 0 52 68,.sameRow 0 52 80,.sameRow 0 52 96,.sameRow 0 52 144,.sameRow 0 52 160,.sameRow 0 65 513,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 72,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 72 80]
private theorem FourPaschPin05pass36 : chunk FourPaschPin05.db FourPaschPin05Pins 36 FourPaschPin05t36 = true := by decide +kernel
theorem FourPaschPin05Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 54 :=
  appendChunk h hs (FourPaschPin05Prefix36 h hs) FourPaschPin05pass36
private def FourPaschPin05t54 : Array Tag := #[.sameRow 0 72 264,.sameRow 0 72 320,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 272]
private theorem FourPaschPin05pass54 : chunk FourPaschPin05.db FourPaschPin05Pins 54 FourPaschPin05t54 = true := by decide +kernel
theorem FourPaschPin05Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 72 :=
  appendChunk h hs (FourPaschPin05Prefix54 h hs) FourPaschPin05pass54
private def FourPaschPin05t72 : Array Tag := #[.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 260 264,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 516,.sameRow 0 513 520]
private theorem FourPaschPin05pass72 : chunk FourPaschPin05.db FourPaschPin05Pins 72 FourPaschPin05t72 = true := by decide +kernel
theorem FourPaschPin05Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 90 :=
  appendChunk h hs (FourPaschPin05Prefix72 h hs) FourPaschPin05pass72
private def FourPaschPin05t90 : Array Tag := #[.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 7 514,.sameRow 1 12 52,.sameRow 1 12 68,.sameRow 1 12 72,.sameRow 1 12 136,.sameRow 1 18 514,.sameRow 1 25 52,.sameRow 1 25 65,.sameRow 1 25 80,.sameRow 1 25 129,.sameRow 1 25 257,.sameRow 1 25 272,.sameRow 1 33 129]
private theorem FourPaschPin05pass90 : chunk FourPaschPin05.db FourPaschPin05Pins 90 FourPaschPin05t90 = true := by decide +kernel
theorem FourPaschPin05Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 108 :=
  appendChunk h hs (FourPaschPin05Prefix90 h hs) FourPaschPin05pass90
private def FourPaschPin05t108 : Array Tag := #[.sameRow 1 42 514,.sameRow 1 52 68,.sameRow 1 52 80,.sameRow 1 52 132,.sameRow 1 52 288,.sameRow 1 65 129,.sameRow 1 65 257,.sameRow 1 66 514,.sameRow 1 68 72,.sameRow 1 68 80,.sameRow 1 68 132,.sameRow 1 68 260,.sameRow 1 68 320,.sameRow 1 72 80,.sameRow 1 72 136,.sameRow 1 72 192,.sameRow 1 72 264,.sameRow 1 72 320]
private theorem FourPaschPin05pass108 : chunk FourPaschPin05.db FourPaschPin05Pins 108 FourPaschPin05t108 = true := by decide +kernel
theorem FourPaschPin05Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 126 :=
  appendChunk h hs (FourPaschPin05Prefix108 h hs) FourPaschPin05pass108
private def FourPaschPin05t126 : Array Tag := #[.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 160,.sameRow 1 129 384,.sameRow 1 130 514,.sameRow 1 132 136,.sameRow 1 132 144,.sameRow 1 132 384,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 272]
private theorem FourPaschPin05pass126 : chunk FourPaschPin05.db FourPaschPin05Pins 126 FourPaschPin05t126 = true := by decide +kernel
theorem FourPaschPin05Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 144 :=
  appendChunk h hs (FourPaschPin05Prefix126 h hs) FourPaschPin05pass126
private def FourPaschPin05t144 : Array Tag := #[.sameRow 1 144 384,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 258 514,.sameRow 1 260 264,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 320,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520]
private theorem FourPaschPin05pass144 : chunk FourPaschPin05.db FourPaschPin05Pins 144 FourPaschPin05t144 = true := by decide +kernel
theorem FourPaschPin05Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 162 :=
  appendChunk h hs (FourPaschPin05Prefix144 h hs) FourPaschPin05pass144
private def FourPaschPin05t162 : Array Tag := #[.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 7 25,.sameRow 2 7 42,.sameRow 2 7 129,.sameRow 2 12 260,.sameRow 2 12 264,.sameRow 2 18 130,.sameRow 2 18 258,.sameRow 2 25 52,.sameRow 2 25 129,.sameRow 2 25 257,.sameRow 2 25 264,.sameRow 2 25 272,.sameRow 2 33 129]
private theorem FourPaschPin05pass162 : chunk FourPaschPin05.db FourPaschPin05Pins 162 FourPaschPin05t162 = true := by decide +kernel
theorem FourPaschPin05Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 180 :=
  appendChunk h hs (FourPaschPin05Prefix162 h hs) FourPaschPin05pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
