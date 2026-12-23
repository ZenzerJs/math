import FourOnePin24Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin24t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [0, 1, 2],.covering 1 [0, 1, 3],.covering 1 [0, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 2],.covering 5 [0, 3]]
private theorem FourOnePin24pass0 : chunk FourOnePin24.db FourOnePin24Pins 0 FourOnePin24t0 = true := by decide +kernel
theorem FourOnePin24Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin24pass0
private def FourOnePin24t18 : Array Tag := #[.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 3],.covering 6 [1, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 130,.sameRow 0 14 132,.sameRow 0 14 136,.sameRow 0 14 260,.sameRow 0 14 264,.sameRow 0 19 528,.sameRow 0 20 528]
private theorem FourOnePin24pass18 : chunk FourOnePin24.db FourOnePin24Pins 18 FourOnePin24t18 = true := by decide +kernel
theorem FourOnePin24Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 36 :=
  appendChunk h hs (FourOnePin24Prefix18 h hs) FourOnePin24pass18
private def FourOnePin24t36 : Array Tag := #[.sameRow 0 24 528,.sameRow 0 34 37,.sameRow 0 34 40,.sameRow 0 34 66,.sameRow 0 34 96,.sameRow 0 34 130,.sameRow 0 34 258,.sameRow 0 34 288,.sameRow 0 37 40,.sameRow 0 37 96,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 160,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 528]
private theorem FourOnePin24pass36 : chunk FourOnePin24.db FourOnePin24Pins 36 FourOnePin24t36 = true := by decide +kernel
theorem FourOnePin24Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 54 :=
  appendChunk h hs (FourOnePin24Prefix36 h hs) FourOnePin24pass36
private def FourOnePin24t54 : Array Tag := #[.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 320,.sameRow 0 73 129,.sameRow 0 73 136,.sameRow 0 73 192,.sameRow 0 80 528,.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 130,.sameRow 0 129 132,.sameRow 0 129 136]
private theorem FourOnePin24pass54 : chunk FourOnePin24.db FourOnePin24Pins 54 FourOnePin24t54 = true := by decide +kernel
theorem FourOnePin24Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 72 :=
  appendChunk h hs (FourOnePin24Prefix54 h hs) FourOnePin24pass54
private def FourOnePin24t72 : Array Tag := #[.sameRow 0 129 160,.sameRow 0 129 192,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 132,.sameRow 0 130 136,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 528,.sameRow 0 257 258,.sameRow 0 257 264,.sameRow 0 257 384]
private theorem FourOnePin24pass72 : chunk FourOnePin24.db FourOnePin24Pins 72 FourOnePin24t72 = true := by decide +kernel
theorem FourOnePin24Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 90 :=
  appendChunk h hs (FourOnePin24Prefix72 h hs) FourOnePin24pass72
private def FourOnePin24t90 : Array Tag := #[.sameRow 0 258 260,.sameRow 0 258 288,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 528,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 528,.sameRow 0 514 528,.sameRow 0 516 528,.sameRow 0 520 528]
private theorem FourOnePin24pass90 : chunk FourOnePin24.db FourOnePin24Pins 90 FourOnePin24t90 = true := by decide +kernel
theorem FourOnePin24Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 108 :=
  appendChunk h hs (FourOnePin24Prefix90 h hs) FourOnePin24pass90
private def FourOnePin24t108 : Array Tag := #[.sameRow 0 528 544,.sameRow 0 528 576,.sameRow 0 528 640,.sameRow 0 528 768,.sameRow 1 14 19,.sameRow 1 14 73,.sameRow 1 14 130,.sameRow 1 14 136,.sameRow 1 19 80,.sameRow 1 19 130,.sameRow 1 19 144,.sameRow 1 19 258,.sameRow 1 19 272,.sameRow 1 20 68,.sameRow 1 20 80,.sameRow 1 20 132,.sameRow 1 20 260,.sameRow 1 20 272]
private theorem FourOnePin24pass108 : chunk FourOnePin24.db FourOnePin24Pins 108 FourOnePin24t108 = true := by decide +kernel
theorem FourOnePin24Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 126 :=
  appendChunk h hs (FourOnePin24Prefix108 h hs) FourOnePin24pass108
private def FourOnePin24t126 : Array Tag := #[.sameRow 1 24 136,.sameRow 1 24 272,.sameRow 1 34 544,.sameRow 1 37 544,.sameRow 1 40 544,.sameRow 1 48 544,.sameRow 1 66 68,.sameRow 1 66 80,.sameRow 1 66 130,.sameRow 1 66 192,.sameRow 1 66 320,.sameRow 1 68 80,.sameRow 1 68 132,.sameRow 1 68 320,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320]
private theorem FourOnePin24pass126 : chunk FourOnePin24.db FourOnePin24Pins 126 FourOnePin24t126 = true := by decide +kernel
theorem FourOnePin24Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 144 :=
  appendChunk h hs (FourOnePin24Prefix126 h hs) FourOnePin24pass126
private def FourOnePin24t144 : Array Tag := #[.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 544,.sameRow 1 129 132,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 132,.sameRow 1 130 136,.sameRow 1 130 144,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 136,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 272,.sameRow 1 144 384]
private theorem FourOnePin24pass144 : chunk FourOnePin24.db FourOnePin24Pins 144 FourOnePin24t144 = true := by decide +kernel
theorem FourOnePin24Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 162 :=
  appendChunk h hs (FourOnePin24Prefix144 h hs) FourOnePin24pass144
private def FourOnePin24t162 : Array Tag := #[.sameRow 1 160 544,.sameRow 1 257 258,.sameRow 1 257 264,.sameRow 1 257 384,.sameRow 1 258 260,.sameRow 1 258 264,.sameRow 1 258 272,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 264,.sameRow 1 260 272,.sameRow 1 260 384,.sameRow 1 264 272,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 384,.sameRow 1 288 544,.sameRow 1 320 384]
private theorem FourOnePin24pass162 : chunk FourOnePin24.db FourOnePin24Pins 162 FourOnePin24t162 = true := by decide +kernel
theorem FourOnePin24Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 180 :=
  appendChunk h hs (FourOnePin24Prefix162 h hs) FourOnePin24pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
