import FourPaschPin02Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin02t0 : Array Tag := #[.covering 2 [0, 1, 2],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 4 [0, 1, 3],.covering 4 [1, 2, 3],.covering 5 [0, 1, 2],.covering 5 [0, 1, 3],.covering 5 [0, 2, 3],.covering 6 [0],.covering 6 [1],.covering 6 [2],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2]]
private theorem FourPaschPin02pass0 : chunk FourPaschPin02.db FourPaschPin02Pins 0 FourPaschPin02t0 = true := by decide +kernel
theorem FourPaschPin02Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin02pass0
private def FourPaschPin02t18 : Array Tag := #[.covering 8 [3],.sameRow 0 7 513,.sameRow 0 12 72,.sameRow 0 18 66,.sameRow 0 18 258,.sameRow 0 25 513,.sameRow 0 33 513,.sameRow 0 42 136,.sameRow 0 42 258,.sameRow 0 52 260,.sameRow 0 52 272,.sameRow 0 65 513,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 72 136,.sameRow 0 72 264]
private theorem FourPaschPin02pass18 : chunk FourPaschPin02.db FourPaschPin02Pins 18 FourPaschPin02t18 = true := by decide +kernel
theorem FourPaschPin02Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 36 :=
  appendChunk h hs (FourPaschPin02Prefix18 h hs) FourPaschPin02pass18
private def FourPaschPin02t36 : Array Tag := #[.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 136 264,.sameRow 0 144 272,.sameRow 0 160 288,.sameRow 0 257 513,.sameRow 0 260 384,.sameRow 0 320 384,.sameRow 0 513 516,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640]
private theorem FourPaschPin02pass36 : chunk FourPaschPin02.db FourPaschPin02Pins 36 FourPaschPin02t36 = true := by decide +kernel
theorem FourPaschPin02Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 54 :=
  appendChunk h hs (FourPaschPin02Prefix36 h hs) FourPaschPin02pass36
private def FourPaschPin02t54 : Array Tag := #[.sameRow 0 513 768,.sameRow 1 7 514,.sameRow 1 12 72,.sameRow 1 12 136,.sameRow 1 18 514,.sameRow 1 25 65,.sameRow 1 33 65,.sameRow 1 42 514,.sameRow 1 52 68,.sameRow 1 52 80,.sameRow 1 52 96,.sameRow 1 52 272,.sameRow 1 52 288,.sameRow 1 65 129,.sameRow 1 65 257,.sameRow 1 66 514,.sameRow 1 68 80,.sameRow 1 68 96]
private theorem FourPaschPin02pass54 : chunk FourPaschPin02.db FourPaschPin02Pins 54 FourPaschPin02t54 = true := by decide +kernel
theorem FourPaschPin02Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 72 :=
  appendChunk h hs (FourPaschPin02Prefix54 h hs) FourPaschPin02pass54
private def FourPaschPin02t72 : Array Tag := #[.sameRow 1 68 132,.sameRow 1 68 260,.sameRow 1 72 136,.sameRow 1 72 264,.sameRow 1 80 96,.sameRow 1 80 144,.sameRow 1 96 160,.sameRow 1 96 288,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 514,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 264,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 288,.sameRow 1 160 384]
private theorem FourPaschPin02pass72 : chunk FourPaschPin02.db FourPaschPin02Pins 72 FourPaschPin02t72 = true := by decide +kernel
theorem FourPaschPin02Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 90 :=
  appendChunk h hs (FourPaschPin02Prefix72 h hs) FourPaschPin02pass72
private def FourPaschPin02t90 : Array Tag := #[.sameRow 1 257 384,.sameRow 1 258 514,.sameRow 1 260 384,.sameRow 1 272 384,.sameRow 1 288 384,.sameRow 1 514 516,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 7 257,.sameRow 2 7 258,.sameRow 2 12 520,.sameRow 2 25 520,.sameRow 2 42 520,.sameRow 2 52 68,.sameRow 2 52 96]
private theorem FourPaschPin02pass90 : chunk FourPaschPin02.db FourPaschPin02Pins 90 FourPaschPin02t90 = true := by decide +kernel
theorem FourPaschPin02Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 108 :=
  appendChunk h hs (FourPaschPin02Prefix90 h hs) FourPaschPin02pass90
private def FourPaschPin02t108 : Array Tag := #[.sameRow 2 65 129,.sameRow 2 65 257,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 80,.sameRow 2 68 132,.sameRow 2 68 260,.sameRow 2 72 520,.sameRow 2 80 96,.sameRow 2 80 144,.sameRow 2 80 272,.sameRow 2 96 160,.sameRow 2 96 288,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 520]
private theorem FourPaschPin02pass108 : chunk FourPaschPin02.db FourPaschPin02Pins 108 FourPaschPin02t108 = true := by decide +kernel
theorem FourPaschPin02Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 126 :=
  appendChunk h hs (FourPaschPin02Prefix108 h hs) FourPaschPin02pass108
private def FourPaschPin02t126 : Array Tag := #[.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 160 288,.sameRow 2 264 520,.sameRow 2 272 384,.sameRow 2 516 520,.sameRow 2 520 528,.sameRow 2 520 544,.sameRow 2 520 576,.sameRow 2 520 640,.sameRow 2 520 768,.sameRow 3 7 130,.sameRow 3 7 257,.sameRow 3 12 25,.sameRow 3 12 136,.sameRow 3 12 264,.sameRow 3 18 130,.sameRow 3 18 258]
private theorem FourPaschPin02pass126 : chunk FourPaschPin02.db FourPaschPin02Pins 126 FourPaschPin02t126 = true := by decide +kernel
theorem FourPaschPin02Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 144 :=
  appendChunk h hs (FourPaschPin02Prefix126 h hs) FourPaschPin02pass126
private def FourPaschPin02t144 : Array Tag := #[.sameRow 3 25 129,.sameRow 3 25 136,.sameRow 3 25 264,.sameRow 3 33 129,.sameRow 3 42 130,.sameRow 3 42 264,.sameRow 3 68 576,.sameRow 3 80 576,.sameRow 3 96 576,.sameRow 3 129 257,.sameRow 3 130 132,.sameRow 3 130 258,.sameRow 3 132 260,.sameRow 3 136 264,.sameRow 3 160 288,.sameRow 3 192 576,.sameRow 3 320 576,.sameRow 3 516 576]
private theorem FourPaschPin02pass144 : chunk FourPaschPin02.db FourPaschPin02Pins 144 FourPaschPin02t144 = true := by decide +kernel
theorem FourPaschPin02Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 162 :=
  appendChunk h hs (FourPaschPin02Prefix144 h hs) FourPaschPin02pass144
private def FourPaschPin02t162 : Array Tag := #[.sameRow 3 528 576,.sameRow 3 544 576,.sameRow 3 576 640,.sameRow 3 576 768,.sameBlock 0 1 12,.sameBlock 0 1 68,.sameBlock 0 1 72,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 320,.sameBlock 0 1 384]
private theorem FourPaschPin02pass162 : chunk FourPaschPin02.db FourPaschPin02Pins 162 FourPaschPin02t162 = true := by decide +kernel
theorem FourPaschPin02Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : Prefix (actual rs) FourPaschPin02.db 180 :=
  appendChunk h hs (FourPaschPin02Prefix162 h hs) FourPaschPin02pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
