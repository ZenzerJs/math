import FourOnePin11Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin11t0 : Array Tag := #[.covering 1 [0, 1, 2],.covering 1 [0, 1, 3],.covering 1 [0, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3]]
private theorem FourOnePin11pass0 : chunk FourOnePin11.db FourOnePin11Pins 0 FourOnePin11t0 = true := by decide +kernel
theorem FourOnePin11Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin11pass0
private def FourOnePin11t18 : Array Tag := #[.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.sameRow 0 14 34,.sameRow 0 14 40,.sameRow 0 14 66]
private theorem FourOnePin11pass18 : chunk FourOnePin11.db FourOnePin11Pins 18 FourOnePin11t18 = true := by decide +kernel
theorem FourOnePin11Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 36 :=
  appendChunk h hs (FourOnePin11Prefix18 h hs) FourOnePin11pass18
private def FourOnePin11t36 : Array Tag := #[.sameRow 0 14 68,.sameRow 0 14 130,.sameRow 0 14 132,.sameRow 0 14 136,.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 14 264,.sameRow 0 19 513,.sameRow 0 20 24,.sameRow 0 20 48,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 144,.sameRow 0 20 260,.sameRow 0 20 272,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 144]
private theorem FourOnePin11pass36 : chunk FourOnePin11.db FourOnePin11Pins 36 FourOnePin11t36 = true := by decide +kernel
theorem FourOnePin11Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 54 :=
  appendChunk h hs (FourOnePin11Prefix36 h hs) FourOnePin11pass36
private def FourOnePin11t54 : Array Tag := #[.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 40,.sameRow 0 34 66,.sameRow 0 34 96,.sameRow 0 34 130,.sameRow 0 34 160,.sameRow 0 34 258,.sameRow 0 34 288,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96]
private theorem FourOnePin11pass54 : chunk FourOnePin11.db FourOnePin11Pins 54 FourOnePin11t54 = true := by decide +kernel
theorem FourOnePin11Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 72 :=
  appendChunk h hs (FourOnePin11Prefix54 h hs) FourOnePin11pass54
private def FourOnePin11t72 : Array Tag := #[.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 68,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 192,.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 513,.sameRow 0 80 96]
private theorem FourOnePin11pass72 : chunk FourOnePin11.db FourOnePin11Pins 72 FourOnePin11t72 = true := by decide +kernel
theorem FourOnePin11Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 90 :=
  appendChunk h hs (FourOnePin11Prefix72 h hs) FourOnePin11pass72
private def FourOnePin11t90 : Array Tag := #[.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 132,.sameRow 0 130 136,.sameRow 0 130 144,.sameRow 0 130 160,.sameRow 0 130 192,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 160]
private theorem FourOnePin11pass90 : chunk FourOnePin11.db FourOnePin11Pins 90 FourOnePin11t90 = true := by decide +kernel
theorem FourOnePin11Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 108 :=
  appendChunk h hs (FourOnePin11Prefix90 h hs) FourOnePin11pass90
private def FourOnePin11t108 : Array Tag := #[.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513]
private theorem FourOnePin11pass108 : chunk FourOnePin11.db FourOnePin11Pins 108 FourOnePin11t108 = true := by decide +kernel
theorem FourOnePin11Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 126 :=
  appendChunk h hs (FourOnePin11Prefix108 h hs) FourOnePin11pass108
private def FourOnePin11t126 : Array Tag := #[.sameRow 0 258 260,.sameRow 0 258 264,.sameRow 0 258 272,.sameRow 0 258 288,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384]
private theorem FourOnePin11pass126 : chunk FourOnePin11.db FourOnePin11Pins 126 FourOnePin11t126 = true := by decide +kernel
theorem FourOnePin11Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 144 :=
  appendChunk h hs (FourOnePin11Prefix126 h hs) FourOnePin11pass126
private def FourOnePin11t144 : Array Tag := #[.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 34,.sameRow 1 14 37,.sameRow 1 14 40,.sameRow 1 14 66,.sameRow 1 14 130,.sameRow 1 14 132,.sameRow 1 14 136]
private theorem FourOnePin11pass144 : chunk FourOnePin11.db FourOnePin11Pins 144 FourOnePin11t144 = true := by decide +kernel
theorem FourOnePin11Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 162 :=
  appendChunk h hs (FourOnePin11Prefix144 h hs) FourOnePin11pass144
private def FourOnePin11t162 : Array Tag := #[.sameRow 1 14 258,.sameRow 1 14 260,.sameRow 1 14 264,.sameRow 1 19 528,.sameRow 1 20 528,.sameRow 1 24 528,.sameRow 1 34 37,.sameRow 1 34 40,.sameRow 1 34 66,.sameRow 1 34 130,.sameRow 1 34 160,.sameRow 1 34 258,.sameRow 1 34 288,.sameRow 1 37 68,.sameRow 1 37 73,.sameRow 1 37 129,.sameRow 1 37 132,.sameRow 1 37 257]
private theorem FourOnePin11pass162 : chunk FourOnePin11.db FourOnePin11Pins 162 FourOnePin11t162 = true := by decide +kernel
theorem FourOnePin11Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 180 :=
  appendChunk h hs (FourOnePin11Prefix162 h hs) FourOnePin11pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
