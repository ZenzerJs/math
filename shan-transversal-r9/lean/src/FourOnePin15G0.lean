import FourOnePin15Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin15t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 3],.covering 4 [1, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [1, 2]]
private theorem FourOnePin15pass0 : chunk FourOnePin15.db FourOnePin15Pins 0 FourOnePin15t0 = true := by decide +kernel
theorem FourOnePin15Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin15pass0
private def FourOnePin15t18 : Array Tag := #[.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 24 40,.sameRow 0 24 136,.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 257,.sameRow 0 37 260]
private theorem FourOnePin15pass18 : chunk FourOnePin15.db FourOnePin15Pins 18 FourOnePin15t18 = true := by decide +kernel
theorem FourOnePin15Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 36 :=
  appendChunk h hs (FourOnePin15Prefix18 h hs) FourOnePin15pass18
private def FourOnePin15t36 : Array Tag := #[.sameRow 0 40 136,.sameRow 0 40 264,.sameRow 0 66 514,.sameRow 0 73 96,.sameRow 0 73 257,.sameRow 0 80 320,.sameRow 0 96 320,.sameRow 0 129 160,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 160,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 272,.sameRow 0 144 384]
private theorem FourOnePin15pass36 : chunk FourOnePin15.db FourOnePin15Pins 36 FourOnePin15t36 = true := by decide +kernel
theorem FourOnePin15Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 54 :=
  appendChunk h hs (FourOnePin15Prefix36 h hs) FourOnePin15pass36
private def FourOnePin15t54 : Array Tag := #[.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 384,.sameRow 0 258 514,.sameRow 0 260 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 516,.sameRow 1 19 129,.sameRow 1 19 257,.sameRow 1 20 516,.sameRow 1 24 40]
private theorem FourOnePin15pass54 : chunk FourOnePin15.db FourOnePin15Pins 54 FourOnePin15t54 = true := by decide +kernel
theorem FourOnePin15Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 72 :=
  appendChunk h hs (FourOnePin15Prefix54 h hs) FourOnePin15pass54
private def FourOnePin15t72 : Array Tag := #[.sameRow 1 34 130,.sameRow 1 34 258,.sameRow 1 37 516,.sameRow 1 40 48,.sameRow 1 40 136,.sameRow 1 40 160,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 160,.sameRow 1 68 516,.sameRow 1 73 129,.sameRow 1 80 96,.sameRow 1 80 192,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 320,.sameRow 1 129 136]
private theorem FourOnePin15pass72 : chunk FourOnePin15.db FourOnePin15Pins 72 FourOnePin15t72 = true := by decide +kernel
theorem FourOnePin15Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 90 :=
  appendChunk h hs (FourOnePin15Prefix72 h hs) FourOnePin15pass72
private def FourOnePin15t90 : Array Tag := #[.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 258,.sameRow 1 132 516,.sameRow 1 136 160,.sameRow 1 144 160,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 192 320,.sameRow 1 257 384,.sameRow 1 260 516,.sameRow 1 264 288,.sameRow 1 320 384,.sameRow 1 513 516,.sameRow 1 516 520,.sameRow 1 516 528,.sameRow 1 516 544,.sameRow 1 516 576]
private theorem FourOnePin15pass90 : chunk FourOnePin15.db FourOnePin15Pins 90 FourOnePin15t90 = true := by decide +kernel
theorem FourOnePin15Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 108 :=
  appendChunk h hs (FourOnePin15Prefix90 h hs) FourOnePin15pass90
private def FourOnePin15t108 : Array Tag := #[.sameRow 1 516 640,.sameRow 1 516 768,.sameRow 2 14 130,.sameRow 2 14 132,.sameRow 2 19 528,.sameRow 2 20 528,.sameRow 2 24 528,.sameRow 2 34 130,.sameRow 2 34 258,.sameRow 2 37 73,.sameRow 2 37 129,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 40 136,.sameRow 2 40 264,.sameRow 2 48 528,.sameRow 2 66 258,.sameRow 2 73 136]
private theorem FourOnePin15pass108 : chunk FourOnePin15.db FourOnePin15Pins 108 FourOnePin15t108 = true := by decide +kernel
theorem FourOnePin15Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 126 :=
  appendChunk h hs (FourOnePin15Prefix108 h hs) FourOnePin15pass108
private def FourOnePin15t126 : Array Tag := #[.sameRow 2 73 257,.sameRow 2 73 320,.sameRow 2 80 528,.sameRow 2 129 160,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 160,.sameRow 2 136 160,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 144 528,.sameRow 2 192 320,.sameRow 2 257 260,.sameRow 2 257 264,.sameRow 2 272 528,.sameRow 2 288 320,.sameRow 2 513 528,.sameRow 2 520 528]
private theorem FourOnePin15pass126 : chunk FourOnePin15.db FourOnePin15Pins 126 FourOnePin15t126 = true := by decide +kernel
theorem FourOnePin15Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 144 :=
  appendChunk h hs (FourOnePin15Prefix126 h hs) FourOnePin15pass126
private def FourOnePin15t144 : Array Tag := #[.sameRow 2 528 544,.sameRow 2 528 576,.sameRow 2 528 640,.sameRow 2 528 768,.sameRow 3 14 130,.sameRow 3 14 132,.sameRow 3 19 37,.sameRow 3 19 48,.sameRow 3 19 130,.sameRow 3 20 37,.sameRow 3 24 48,.sameRow 3 24 136,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 48,.sameRow 3 34 130,.sameRow 3 34 258,.sameRow 3 37 129]
private theorem FourOnePin15pass144 : chunk FourOnePin15.db FourOnePin15Pins 144 FourOnePin15t144 = true := by decide +kernel
theorem FourOnePin15Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 162 :=
  appendChunk h hs (FourOnePin15Prefix144 h hs) FourOnePin15pass144
private def FourOnePin15t162 : Array Tag := #[.sameRow 3 37 132,.sameRow 3 37 160,.sameRow 3 37 260,.sameRow 3 40 48,.sameRow 3 40 136,.sameRow 3 40 264,.sameRow 3 48 144,.sameRow 3 48 160,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 576,.sameRow 3 68 576,.sameRow 3 73 576,.sameRow 3 80 576,.sameRow 3 96 576,.sameRow 3 129 257,.sameRow 3 129 384,.sameRow 3 132 136]
private theorem FourOnePin15pass162 : chunk FourOnePin15.db FourOnePin15Pins 162 FourOnePin15t162 = true := by decide +kernel
theorem FourOnePin15Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 180 :=
  appendChunk h hs (FourOnePin15Prefix162 h hs) FourOnePin15pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
