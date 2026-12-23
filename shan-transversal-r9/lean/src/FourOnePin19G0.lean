import FourOnePin19Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin19t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 3],.covering 5 [1, 3],.covering 6 [0, 1],.covering 6 [0, 2]]
private theorem FourOnePin19pass0 : chunk FourOnePin19.db FourOnePin19Pins 0 FourOnePin19t0 = true := by decide +kernel
theorem FourOnePin19Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin19pass0
private def FourOnePin19t18 : Array Tag := #[.covering 6 [1, 2],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 24,.sameRow 0 20 48,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 260,.sameRow 0 20 272]
private theorem FourOnePin19pass18 : chunk FourOnePin19.db FourOnePin19Pins 18 FourOnePin19t18 = true := by decide +kernel
theorem FourOnePin19Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 36 :=
  appendChunk h hs (FourOnePin19Prefix18 h hs) FourOnePin19pass18
private def FourOnePin19t36 : Array Tag := #[.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 40,.sameRow 0 37 73,.sameRow 0 37 288,.sameRow 0 40 48,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 272]
private theorem FourOnePin19pass36 : chunk FourOnePin19.db FourOnePin19Pins 36 FourOnePin19t36 = true := by decide +kernel
theorem FourOnePin19Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 54 :=
  appendChunk h hs (FourOnePin19Prefix36 h hs) FourOnePin19pass36
private def FourOnePin19t54 : Array Tag := #[.sameRow 0 48 288,.sameRow 0 66 514,.sameRow 0 68 73,.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 260,.sameRow 0 73 136,.sameRow 0 73 257,.sameRow 0 73 264,.sameRow 0 96 160,.sameRow 0 129 136,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 260]
private theorem FourOnePin19pass54 : chunk FourOnePin19.db FourOnePin19Pins 54 FourOnePin19t54 = true := by decide +kernel
theorem FourOnePin19Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 72 :=
  appendChunk h hs (FourOnePin19Prefix54 h hs) FourOnePin19pass54
private def FourOnePin19t72 : Array Tag := #[.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 257 260,.sameRow 0 257 264,.sameRow 0 257 384,.sameRow 0 258 514,.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 384,.sameRow 0 264 272]
private theorem FourOnePin19pass72 : chunk FourOnePin19.db FourOnePin19Pins 72 FourOnePin19t72 = true := by decide +kernel
theorem FourOnePin19Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 90 :=
  appendChunk h hs (FourOnePin19Prefix72 h hs) FourOnePin19pass72
private def FourOnePin19t90 : Array Tag := #[.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 384,.sameRow 0 288 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 34,.sameRow 1 14 132,.sameRow 1 14 136,.sameRow 1 14 258,.sameRow 1 19 528,.sameRow 1 20 528]
private theorem FourOnePin19pass90 : chunk FourOnePin19.db FourOnePin19Pins 90 FourOnePin19t90 = true := by decide +kernel
theorem FourOnePin19Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 108 :=
  appendChunk h hs (FourOnePin19Prefix90 h hs) FourOnePin19pass90
private def FourOnePin19t108 : Array Tag := #[.sameRow 1 24 528,.sameRow 1 34 37,.sameRow 1 34 66,.sameRow 1 34 96,.sameRow 1 34 130,.sameRow 1 34 160,.sameRow 1 34 258,.sameRow 1 37 132,.sameRow 1 37 257,.sameRow 1 40 136,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 528,.sameRow 1 66 96,.sameRow 1 66 130,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 132]
private theorem FourOnePin19pass108 : chunk FourOnePin19.db FourOnePin19Pins 108 FourOnePin19t108 = true := by decide +kernel
theorem FourOnePin19Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 126 :=
  appendChunk h hs (FourOnePin19Prefix108 h hs) FourOnePin19pass108
private def FourOnePin19t126 : Array Tag := #[.sameRow 1 68 320,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 528,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 129 132,.sameRow 1 129 136,.sameRow 1 129 160,.sameRow 1 129 257,.sameRow 1 130 136,.sameRow 1 130 160,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 132 136]
private theorem FourOnePin19pass126 : chunk FourOnePin19.db FourOnePin19Pins 126 FourOnePin19t126 = true := by decide +kernel
theorem FourOnePin19Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 144 :=
  appendChunk h hs (FourOnePin19Prefix126 h hs) FourOnePin19pass126
private def FourOnePin19t144 : Array Tag := #[.sameRow 1 132 160,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 528,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 192 320,.sameRow 1 257 260,.sameRow 1 257 264,.sameRow 1 257 288,.sameRow 1 257 320,.sameRow 1 258 260,.sameRow 1 258 264]
private theorem FourOnePin19pass144 : chunk FourOnePin19.db FourOnePin19Pins 144 FourOnePin19t144 = true := by decide +kernel
theorem FourOnePin19Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 162 :=
  appendChunk h hs (FourOnePin19Prefix144 h hs) FourOnePin19pass144
private def FourOnePin19t162 : Array Tag := #[.sameRow 1 258 288,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 264,.sameRow 1 260 288,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 528,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 513 528,.sameRow 1 516 528,.sameRow 1 520 528,.sameRow 1 528 544,.sameRow 1 528 576]
private theorem FourOnePin19pass162 : chunk FourOnePin19.db FourOnePin19Pins 162 FourOnePin19t162 = true := by decide +kernel
theorem FourOnePin19Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 180 :=
  appendChunk h hs (FourOnePin19Prefix162 h hs) FourOnePin19pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
