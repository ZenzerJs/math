import FourOnePin25Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin25t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [0, 1, 2],.covering 1 [0, 1, 3],.covering 1 [0, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 2],.covering 5 [0, 3]]
private theorem FourOnePin25pass0 : chunk FourOnePin25.db FourOnePin25Pins 0 FourOnePin25t0 = true := by decide +kernel
theorem FourOnePin25Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin25pass0
private def FourOnePin25t18 : Array Tag := #[.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.sameRow 0 14 40,.sameRow 0 14 66,.sameRow 0 14 68,.sameRow 0 14 73,.sameRow 0 14 130]
private theorem FourOnePin25pass18 : chunk FourOnePin25.db FourOnePin25Pins 18 FourOnePin25t18 = true := by decide +kernel
theorem FourOnePin25Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 36 :=
  appendChunk h hs (FourOnePin25Prefix18 h hs) FourOnePin25pass18
private def FourOnePin25t36 : Array Tag := #[.sameRow 0 14 132,.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 14 264,.sameRow 0 19 528,.sameRow 0 20 528,.sameRow 0 24 528,.sameRow 0 34 96,.sameRow 0 34 130,.sameRow 0 34 160,.sameRow 0 34 288,.sameRow 0 37 40,.sameRow 0 37 68,.sameRow 0 37 73,.sameRow 0 37 96,.sameRow 0 37 129,.sameRow 0 37 160,.sameRow 0 37 257]
private theorem FourOnePin25pass36 : chunk FourOnePin25.db FourOnePin25Pins 36 FourOnePin25t36 = true := by decide +kernel
theorem FourOnePin25Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 54 :=
  appendChunk h hs (FourOnePin25Prefix36 h hs) FourOnePin25pass36
private def FourOnePin25t54 : Array Tag := #[.sameRow 0 37 260,.sameRow 0 37 288,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 528,.sameRow 0 66 68,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 73,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260]
private theorem FourOnePin25pass54 : chunk FourOnePin25.db FourOnePin25Pins 54 FourOnePin25t54 = true := by decide +kernel
theorem FourOnePin25Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 72 :=
  appendChunk h hs (FourOnePin25Prefix54 h hs) FourOnePin25pass54
private def FourOnePin25t72 : Array Tag := #[.sameRow 0 68 320,.sameRow 0 73 96,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 192,.sameRow 0 73 257,.sameRow 0 73 264,.sameRow 0 73 320,.sameRow 0 80 528,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 129 130,.sameRow 0 129 136,.sameRow 0 129 192,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 132]
private theorem FourOnePin25pass72 : chunk FourOnePin25.db FourOnePin25Pins 72 FourOnePin25t72 = true := by decide +kernel
theorem FourOnePin25Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 90 :=
  appendChunk h hs (FourOnePin25Prefix72 h hs) FourOnePin25pass72
private def FourOnePin25t90 : Array Tag := #[.sameRow 0 130 136,.sameRow 0 130 160,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 528,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 384,.sameRow 0 257 258,.sameRow 0 257 260,.sameRow 0 257 264]
private theorem FourOnePin25pass90 : chunk FourOnePin25.db FourOnePin25Pins 90 FourOnePin25t90 = true := by decide +kernel
theorem FourOnePin25Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 108 :=
  appendChunk h hs (FourOnePin25Prefix90 h hs) FourOnePin25pass90
private def FourOnePin25t108 : Array Tag := #[.sameRow 0 257 288,.sameRow 0 257 320,.sameRow 0 257 384,.sameRow 0 258 260,.sameRow 0 258 264,.sameRow 0 258 288,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 528,.sameRow 0 288 384,.sameRow 0 320 384]
private theorem FourOnePin25pass108 : chunk FourOnePin25.db FourOnePin25Pins 108 FourOnePin25t108 = true := by decide +kernel
theorem FourOnePin25Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 126 :=
  appendChunk h hs (FourOnePin25Prefix108 h hs) FourOnePin25pass108
private def FourOnePin25t126 : Array Tag := #[.sameRow 0 513 528,.sameRow 0 514 528,.sameRow 0 516 528,.sameRow 0 520 528,.sameRow 0 528 544,.sameRow 0 528 576,.sameRow 0 528 640,.sameRow 0 528 768,.sameRow 1 14 19,.sameRow 1 14 66,.sameRow 1 14 68,.sameRow 1 14 130,.sameRow 1 14 132,.sameRow 1 14 258,.sameRow 1 14 260,.sameRow 1 19 20,.sameRow 1 19 24,.sameRow 1 19 66]
private theorem FourOnePin25pass126 : chunk FourOnePin25.db FourOnePin25Pins 126 FourOnePin25t126 = true := by decide +kernel
theorem FourOnePin25Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 144 :=
  appendChunk h hs (FourOnePin25Prefix126 h hs) FourOnePin25pass126
private def FourOnePin25t144 : Array Tag := #[.sameRow 1 19 73,.sameRow 1 19 80,.sameRow 1 19 129,.sameRow 1 19 130,.sameRow 1 19 144,.sameRow 1 19 257,.sameRow 1 19 258,.sameRow 1 19 272,.sameRow 1 20 80,.sameRow 1 20 144,.sameRow 1 20 260,.sameRow 1 20 272,.sameRow 1 24 73,.sameRow 1 24 80,.sameRow 1 34 544,.sameRow 1 37 544,.sameRow 1 40 544,.sameRow 1 48 544]
private theorem FourOnePin25pass144 : chunk FourOnePin25.db FourOnePin25Pins 144 FourOnePin25t144 = true := by decide +kernel
theorem FourOnePin25Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 162 :=
  appendChunk h hs (FourOnePin25Prefix144 h hs) FourOnePin25pass144
private def FourOnePin25t162 : Array Tag := #[.sameRow 1 66 68,.sameRow 1 66 73,.sameRow 1 66 80,.sameRow 1 66 130,.sameRow 1 66 192,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 132,.sameRow 1 68 260,.sameRow 1 68 320,.sameRow 1 73 129,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 144,.sameRow 1 80 272,.sameRow 1 96 544]
private theorem FourOnePin25pass162 : chunk FourOnePin25.db FourOnePin25Pins 162 FourOnePin25t162 = true := by decide +kernel
theorem FourOnePin25Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 180 :=
  appendChunk h hs (FourOnePin25Prefix162 h hs) FourOnePin25pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
