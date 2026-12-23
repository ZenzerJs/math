import FourOnePin22Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin22t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 2],.covering 5 [0, 3]]
private theorem FourOnePin22pass0 : chunk FourOnePin22.db FourOnePin22Pins 0 FourOnePin22t0 = true := by decide +kernel
theorem FourOnePin22Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin22pass0
private def FourOnePin22t18 : Array Tag := #[.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 3],.covering 6 [1, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 24,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144]
private theorem FourOnePin22pass18 : chunk FourOnePin22.db FourOnePin22Pins 18 FourOnePin22t18 = true := by decide +kernel
theorem FourOnePin22Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 36 :=
  appendChunk h hs (FourOnePin22Prefix18 h hs) FourOnePin22pass18
private def FourOnePin22t36 : Array Tag := #[.sameRow 0 20 260,.sameRow 0 20 272,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 160,.sameRow 0 40 48,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160]
private theorem FourOnePin22pass36 : chunk FourOnePin22.db FourOnePin22Pins 36 FourOnePin22t36 = true := by decide +kernel
theorem FourOnePin22Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 54 :=
  appendChunk h hs (FourOnePin22Prefix36 h hs) FourOnePin22pass36
private def FourOnePin22t54 : Array Tag := #[.sameRow 0 48 272,.sameRow 0 66 514,.sameRow 0 68 80,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 192,.sameRow 0 80 192,.sameRow 0 96 160,.sameRow 0 129 132,.sameRow 0 129 136,.sameRow 0 129 144,.sameRow 0 129 160,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 136]
private theorem FourOnePin22pass54 : chunk FourOnePin22.db FourOnePin22Pins 54 FourOnePin22t54 = true := by decide +kernel
theorem FourOnePin22Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 72 :=
  appendChunk h hs (FourOnePin22Prefix54 h hs) FourOnePin22pass54
private def FourOnePin22t72 : Array Tag := #[.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 260,.sameRow 0 257 264,.sameRow 0 257 384,.sameRow 0 258 514]
private theorem FourOnePin22pass72 : chunk FourOnePin22.db FourOnePin22Pins 72 FourOnePin22t72 = true := by decide +kernel
theorem FourOnePin22Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 90 :=
  appendChunk h hs (FourOnePin22Prefix72 h hs) FourOnePin22pass72
private def FourOnePin22t90 : Array Tag := #[.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 384,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640]
private theorem FourOnePin22pass90 : chunk FourOnePin22.db FourOnePin22Pins 90 FourOnePin22t90 = true := by decide +kernel
theorem FourOnePin22Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 108 :=
  appendChunk h hs (FourOnePin22Prefix90 h hs) FourOnePin22pass90
private def FourOnePin22t108 : Array Tag := #[.sameRow 0 514 768,.sameRow 1 14 19,.sameRow 1 14 20,.sameRow 1 14 24,.sameRow 1 14 68,.sameRow 1 14 130,.sameRow 1 14 132,.sameRow 1 14 136,.sameRow 1 14 264,.sameRow 1 19 20,.sameRow 1 19 129,.sameRow 1 19 130,.sameRow 1 19 272,.sameRow 1 20 68,.sameRow 1 20 260,.sameRow 1 20 272,.sameRow 1 24 73,.sameRow 1 24 80]
private theorem FourOnePin22pass108 : chunk FourOnePin22.db FourOnePin22Pins 108 FourOnePin22t108 = true := by decide +kernel
theorem FourOnePin22Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 126 :=
  appendChunk h hs (FourOnePin22Prefix108 h hs) FourOnePin22pass108
private def FourOnePin22t126 : Array Tag := #[.sameRow 1 24 136,.sameRow 1 24 264,.sameRow 1 24 272,.sameRow 1 34 544,.sameRow 1 37 544,.sameRow 1 40 544,.sameRow 1 48 544,.sameRow 1 68 80,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 320,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 80 192,.sameRow 1 80 272]
private theorem FourOnePin22pass126 : chunk FourOnePin22.db FourOnePin22Pins 126 FourOnePin22t126 = true := by decide +kernel
theorem FourOnePin22Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 144 :=
  appendChunk h hs (FourOnePin22Prefix126 h hs) FourOnePin22pass126
private def FourOnePin22t144 : Array Tag := #[.sameRow 1 80 320,.sameRow 1 96 544,.sameRow 1 129 130,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 136,.sameRow 1 130 144,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 136,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 272]
private theorem FourOnePin22pass144 : chunk FourOnePin22.db FourOnePin22Pins 144 FourOnePin22t144 = true := by decide +kernel
theorem FourOnePin22Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 162 :=
  appendChunk h hs (FourOnePin22Prefix144 h hs) FourOnePin22pass144
private def FourOnePin22t162 : Array Tag := #[.sameRow 1 144 384,.sameRow 1 160 544,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 264,.sameRow 1 257 272,.sameRow 1 258 264,.sameRow 1 260 264,.sameRow 1 260 272,.sameRow 1 260 384,.sameRow 1 264 272,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 544,.sameRow 1 320 384,.sameRow 1 513 544]
private theorem FourOnePin22pass162 : chunk FourOnePin22.db FourOnePin22Pins 162 FourOnePin22t162 = true := by decide +kernel
theorem FourOnePin22Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin22Pins,chosen rs p) : Prefix (actual rs) FourOnePin22.db 180 :=
  appendChunk h hs (FourOnePin22Prefix162 h hs) FourOnePin22pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
