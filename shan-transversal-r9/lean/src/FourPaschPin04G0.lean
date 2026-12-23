import FourPaschPin04Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin04t0 : Array Tag := #[.covering 0 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 5 [0, 1, 2],.covering 5 [0, 1, 3],.covering 5 [0, 2, 3],.covering 6 [0],.covering 6 [1],.covering 6 [2],.covering 7 [0],.covering 7 [1],.covering 7 [2]]
private theorem FourPaschPin04pass0 : chunk FourPaschPin04.db FourPaschPin04Pins 0 FourPaschPin04t0 = true := by decide +kernel
theorem FourPaschPin04Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin04pass0
private def FourPaschPin04t18 : Array Tag := #[.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 7 513,.sameRow 0 12 132,.sameRow 0 12 136,.sameRow 0 12 260,.sameRow 0 12 264,.sameRow 0 25 513,.sameRow 0 33 513,.sameRow 0 42 66,.sameRow 0 42 288,.sameRow 0 52 96,.sameRow 0 52 132,.sameRow 0 52 144,.sameRow 0 52 160]
private theorem FourPaschPin04pass18 : chunk FourPaschPin04.db FourPaschPin04Pins 18 FourPaschPin04t18 = true := by decide +kernel
theorem FourPaschPin04Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 36 :=
  appendChunk h hs (FourPaschPin04Prefix18 h hs) FourPaschPin04pass18
private def FourPaschPin04t36 : Array Tag := #[.sameRow 0 52 272,.sameRow 0 52 288,.sameRow 0 65 513,.sameRow 0 66 68,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 320,.sameRow 0 72 136,.sameRow 0 72 192,.sameRow 0 72 320,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320]
private theorem FourPaschPin04pass36 : chunk FourPaschPin04.db FourPaschPin04Pins 36 FourPaschPin04t36 = true := by decide +kernel
theorem FourPaschPin04Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 54 :=
  appendChunk h hs (FourPaschPin04Prefix36 h hs) FourPaschPin04pass36
private def FourPaschPin04t54 : Array Tag := #[.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 132 136,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 144 160,.sameRow 0 144 272,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260]
private theorem FourPaschPin04pass54 : chunk FourPaschPin04.db FourPaschPin04Pins 54 FourPaschPin04t54 = true := by decide +kernel
theorem FourPaschPin04Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 72 :=
  appendChunk h hs (FourPaschPin04Prefix54 h hs) FourPaschPin04pass54
private def FourPaschPin04t72 : Array Tag := #[.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 288 320,.sameRow 0 320 384,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 7 514,.sameRow 1 12 68]
private theorem FourPaschPin04pass72 : chunk FourPaschPin04.db FourPaschPin04Pins 72 FourPaschPin04t72 = true := by decide +kernel
theorem FourPaschPin04Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 90 :=
  appendChunk h hs (FourPaschPin04Prefix72 h hs) FourPaschPin04pass72
private def FourPaschPin04t90 : Array Tag := #[.sameRow 1 12 132,.sameRow 1 12 260,.sameRow 1 12 264,.sameRow 1 25 257,.sameRow 1 25 272,.sameRow 1 33 65,.sameRow 1 33 96,.sameRow 1 42 514,.sameRow 1 52 80,.sameRow 1 52 96,.sameRow 1 52 260,.sameRow 1 52 272,.sameRow 1 52 288,.sameRow 1 65 68,.sameRow 1 65 129,.sameRow 1 65 257,.sameRow 1 66 514,.sameRow 1 68 132]
private theorem FourPaschPin04pass90 : chunk FourPaschPin04.db FourPaschPin04Pins 90 FourPaschPin04t90 = true := by decide +kernel
theorem FourPaschPin04Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 108 :=
  appendChunk h hs (FourPaschPin04Prefix90 h hs) FourPaschPin04pass90
private def FourPaschPin04t108 : Array Tag := #[.sameRow 1 68 260,.sameRow 1 80 144,.sameRow 1 80 272,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 272,.sameRow 1 160 192,.sameRow 1 160 384,.sameRow 1 192 384,.sameRow 1 257 260,.sameRow 1 257 264]
private theorem FourPaschPin04pass108 : chunk FourPaschPin04.db FourPaschPin04Pins 108 FourPaschPin04t108 = true := by decide +kernel
theorem FourPaschPin04Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 126 :=
  appendChunk h hs (FourPaschPin04Prefix108 h hs) FourPaschPin04pass108
private def FourPaschPin04t126 : Array Tag := #[.sameRow 1 258 514,.sameRow 1 260 264,.sameRow 1 260 272,.sameRow 1 260 288,.sameRow 1 260 384,.sameRow 1 264 384,.sameRow 1 288 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 7 130,.sameRow 2 12 68,.sameRow 2 12 132,.sameRow 2 12 264,.sameRow 2 25 528]
private theorem FourPaschPin04pass126 : chunk FourPaschPin04.db FourPaschPin04Pins 126 FourPaschPin04t126 = true := by decide +kernel
theorem FourPaschPin04Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 144 :=
  appendChunk h hs (FourPaschPin04Prefix126 h hs) FourPaschPin04pass126
private def FourPaschPin04t144 : Array Tag := #[.sameRow 2 33 65,.sameRow 2 52 528,.sameRow 2 65 96,.sameRow 2 65 129,.sameRow 2 65 257,.sameRow 2 65 320,.sameRow 2 66 72,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 72,.sameRow 2 80 528,.sameRow 2 96 160,.sameRow 2 96 288,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 130 384,.sameRow 2 132 136,.sameRow 2 132 260]
private theorem FourPaschPin04pass144 : chunk FourPaschPin04.db FourPaschPin04Pins 144 FourPaschPin04t144 = true := by decide +kernel
theorem FourPaschPin04Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 162 :=
  appendChunk h hs (FourPaschPin04Prefix144 h hs) FourPaschPin04pass144
private def FourPaschPin04t162 : Array Tag := #[.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 528,.sameRow 2 260 264,.sameRow 2 260 384,.sameRow 2 264 384,.sameRow 2 272 528,.sameRow 2 288 384,.sameRow 2 320 384,.sameRow 2 516 528,.sameRow 2 520 528,.sameRow 2 528 544,.sameRow 2 528 576,.sameRow 2 528 640,.sameRow 2 528 768,.sameRow 3 12 260,.sameRow 3 25 33,.sameRow 3 25 272]
private theorem FourPaschPin04pass162 : chunk FourPaschPin04.db FourPaschPin04Pins 162 FourPaschPin04t162 = true := by decide +kernel
theorem FourPaschPin04Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 180 :=
  appendChunk h hs (FourPaschPin04Prefix162 h hs) FourPaschPin04pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
