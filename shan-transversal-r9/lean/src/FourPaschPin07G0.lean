import FourPaschPin07Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin07t0 : Array Tag := #[.covering 1 [0, 1, 2],.covering 1 [0, 1, 3],.covering 1 [0, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1, 2],.covering 4 [0, 1, 3],.covering 4 [0, 2, 3],.covering 4 [1, 2, 3],.covering 5 [0, 1, 2],.covering 5 [0, 1, 3]]
private theorem FourPaschPin07pass0 : chunk FourPaschPin07.db FourPaschPin07Pins 0 FourPaschPin07t0 = true := by decide +kernel
theorem FourPaschPin07Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin07pass0
private def FourPaschPin07t18 : Array Tag := #[.covering 5 [0, 2, 3],.covering 6 [0],.covering 6 [2],.covering 6 [3],.covering 7 [0],.covering 7 [1],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.sameRow 0 7 513,.sameRow 0 12 42,.sameRow 0 12 68,.sameRow 0 12 72,.sameRow 0 12 132,.sameRow 0 12 136,.sameRow 0 12 260,.sameRow 0 12 264]
private theorem FourPaschPin07pass18 : chunk FourPaschPin07.db FourPaschPin07Pins 18 FourPaschPin07t18 = true := by decide +kernel
theorem FourPaschPin07Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 36 :=
  appendChunk h hs (FourPaschPin07Prefix18 h hs) FourPaschPin07pass18
private def FourPaschPin07t36 : Array Tag := #[.sameRow 0 18 80,.sameRow 0 18 258,.sameRow 0 18 272,.sameRow 0 25 513,.sameRow 0 33 513,.sameRow 0 42 52,.sameRow 0 42 66,.sameRow 0 42 72,.sameRow 0 42 96,.sameRow 0 42 130,.sameRow 0 42 136,.sameRow 0 42 160,.sameRow 0 42 258,.sameRow 0 42 264,.sameRow 0 42 288,.sameRow 0 52 68,.sameRow 0 52 80,.sameRow 0 52 96]
private theorem FourPaschPin07pass36 : chunk FourPaschPin07.db FourPaschPin07Pins 36 FourPaschPin07t36 = true := by decide +kernel
theorem FourPaschPin07Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 54 :=
  appendChunk h hs (FourPaschPin07Prefix36 h hs) FourPaschPin07pass36
private def FourPaschPin07t54 : Array Tag := #[.sameRow 0 52 132,.sameRow 0 52 144,.sameRow 0 52 160,.sameRow 0 52 260,.sameRow 0 52 272,.sameRow 0 52 288,.sameRow 0 65 513,.sameRow 0 66 68,.sameRow 0 66 72,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 192,.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 72,.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 132]
private theorem FourPaschPin07pass54 : chunk FourPaschPin07.db FourPaschPin07Pins 54 FourPaschPin07t54 = true := by decide +kernel
theorem FourPaschPin07Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 72 :=
  appendChunk h hs (FourPaschPin07Prefix54 h hs) FourPaschPin07pass54
private def FourPaschPin07t72 : Array Tag := #[.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 72 80,.sameRow 0 72 96,.sameRow 0 72 136,.sameRow 0 72 192,.sameRow 0 72 264,.sameRow 0 72 320,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 129 513,.sameRow 0 130 132,.sameRow 0 130 136]
private theorem FourPaschPin07pass72 : chunk FourPaschPin07.db FourPaschPin07Pins 72 FourPaschPin07t72 = true := by decide +kernel
theorem FourPaschPin07Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 90 :=
  appendChunk h hs (FourPaschPin07Prefix72 h hs) FourPaschPin07pass72
private def FourPaschPin07t90 : Array Tag := #[.sameRow 0 130 160,.sameRow 0 130 192,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 288]
private theorem FourPaschPin07pass90 : chunk FourPaschPin07.db FourPaschPin07Pins 90 FourPaschPin07t90 = true := by decide +kernel
theorem FourPaschPin07Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 108 :=
  appendChunk h hs (FourPaschPin07Prefix90 h hs) FourPaschPin07pass90
private def FourPaschPin07t108 : Array Tag := #[.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260,.sameRow 0 258 264,.sameRow 0 258 272,.sameRow 0 258 288,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 264 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 320 384,.sameRow 0 513 514]
private theorem FourPaschPin07pass108 : chunk FourPaschPin07.db FourPaschPin07Pins 108 FourPaschPin07t108 = true := by decide +kernel
theorem FourPaschPin07Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 126 :=
  appendChunk h hs (FourPaschPin07Prefix108 h hs) FourPaschPin07pass108
private def FourPaschPin07t126 : Array Tag := #[.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 7 25,.sameRow 1 7 129,.sameRow 1 7 132,.sameRow 1 7 257,.sameRow 1 7 258,.sameRow 1 7 260,.sameRow 1 12 264,.sameRow 1 18 130,.sameRow 1 18 258,.sameRow 1 25 257,.sameRow 1 25 264]
private theorem FourPaschPin07pass126 : chunk FourPaschPin07.db FourPaschPin07Pins 126 FourPaschPin07t126 = true := by decide +kernel
theorem FourPaschPin07Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 144 :=
  appendChunk h hs (FourPaschPin07Prefix126 h hs) FourPaschPin07pass126
private def FourPaschPin07t144 : Array Tag := #[.sameRow 1 33 129,.sameRow 1 33 257,.sameRow 1 42 160,.sameRow 1 42 258,.sameRow 1 42 264,.sameRow 1 42 288,.sameRow 1 52 132,.sameRow 1 52 160,.sameRow 1 52 260,.sameRow 1 52 272,.sameRow 1 52 288,.sameRow 1 66 576,.sameRow 1 68 576,.sameRow 1 72 576,.sameRow 1 80 576,.sameRow 1 96 576,.sameRow 1 129 257,.sameRow 1 130 132]
private theorem FourPaschPin07pass144 : chunk FourPaschPin07.db FourPaschPin07Pins 144 FourPaschPin07t144 = true := by decide +kernel
theorem FourPaschPin07Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 162 :=
  appendChunk h hs (FourPaschPin07Prefix144 h hs) FourPaschPin07pass144
private def FourPaschPin07t162 : Array Tag := #[.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 288,.sameRow 1 192 576,.sameRow 1 257 260,.sameRow 1 258 260,.sameRow 1 258 264,.sameRow 1 258 272,.sameRow 1 258 384,.sameRow 1 260 272,.sameRow 1 260 288]
private theorem FourPaschPin07pass162 : chunk FourPaschPin07.db FourPaschPin07Pins 162 FourPaschPin07t162 = true := by decide +kernel
theorem FourPaschPin07Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 180 :=
  appendChunk h hs (FourPaschPin07Prefix162 h hs) FourPaschPin07pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
