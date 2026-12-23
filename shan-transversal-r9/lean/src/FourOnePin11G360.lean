import FourOnePin11G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin11t360 : Array Tag := #[.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 80,.sameRow 3 24 144,.sameRow 3 34 37,.sameRow 3 34 40,.sameRow 3 34 48,.sameRow 3 34 66,.sameRow 3 34 96,.sameRow 3 34 130,.sameRow 3 34 160,.sameRow 3 37 68,.sameRow 3 37 96,.sameRow 3 37 129]
private theorem FourOnePin11pass360 : chunk FourOnePin11.db FourOnePin11Pins 360 FourOnePin11t360 = true := by decide +kernel
theorem FourOnePin11Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 378 :=
  appendChunk h hs (FourOnePin11Prefix360 h hs) FourOnePin11pass360
private def FourOnePin11t378 : Array Tag := #[.sameRow 3 37 132,.sameRow 3 37 160,.sameRow 3 40 48,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 160,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 144,.sameRow 3 48 160,.sameRow 3 66 68,.sameRow 3 66 73,.sameRow 3 66 80,.sameRow 3 66 96,.sameRow 3 66 130,.sameRow 3 66 192,.sameRow 3 68 73,.sameRow 3 68 80]
private theorem FourOnePin11pass378 : chunk FourOnePin11.db FourOnePin11Pins 378 FourOnePin11t378 = true := by decide +kernel
theorem FourOnePin11Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 396 :=
  appendChunk h hs (FourOnePin11Prefix378 h hs) FourOnePin11pass378
private def FourOnePin11t396 : Array Tag := #[.sameRow 3 68 96,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 73 96,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 80 96,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 96 160,.sameRow 3 96 192,.sameRow 3 130 132,.sameRow 3 130 136,.sameRow 3 130 144,.sameRow 3 130 160,.sameRow 3 130 192,.sameRow 3 132 136]
private theorem FourOnePin11pass396 : chunk FourOnePin11.db FourOnePin11Pins 396 FourOnePin11t396 = true := by decide +kernel
theorem FourOnePin11Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 414 :=
  appendChunk h hs (FourOnePin11Prefix396 h hs) FourOnePin11pass396
private def FourOnePin11t414 : Array Tag := #[.sameRow 3 132 144,.sameRow 3 132 160,.sameRow 3 132 192,.sameRow 3 136 144,.sameRow 3 136 160,.sameRow 3 136 192,.sameRow 3 144 192,.sameRow 3 160 192,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768,.sameRow 3 288 768,.sameRow 3 320 768,.sameRow 3 384 768,.sameRow 3 514 768,.sameRow 3 516 768,.sameRow 3 520 768]
private theorem FourOnePin11pass414 : chunk FourOnePin11.db FourOnePin11Pins 414 FourOnePin11t414 = true := by decide +kernel
theorem FourOnePin11Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 432 :=
  appendChunk h hs (FourOnePin11Prefix414 h hs) FourOnePin11pass414
private def FourOnePin11t432 : Array Tag := #[.sameRow 3 544 768,.sameRow 3 576 768,.sameBlock 0 1 14,.sameBlock 0 1 34,.sameBlock 0 1 40,.sameBlock 0 1 66,.sameBlock 0 1 68,.sameBlock 0 1 96,.sameBlock 0 1 130,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 258,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 288,.sameBlock 0 1 320]
private theorem FourOnePin11pass432 : chunk FourOnePin11.db FourOnePin11Pins 432 FourOnePin11t432 = true := by decide +kernel
theorem FourOnePin11Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 450 :=
  appendChunk h hs (FourOnePin11Prefix432 h hs) FourOnePin11pass432
private def FourOnePin11t450 : Array Tag := #[.sameBlock 0 1 384,.twoTriples 0 1 14 37,.twoTriples 0 1 14 73,.sameBlock 0 2 14,.sameBlock 0 2 34,.sameBlock 0 2 40,.sameBlock 0 2 48,.sameBlock 0 2 66,.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.twoTriples 0 2 14 37]
private theorem FourOnePin11pass450 : chunk FourOnePin11.db FourOnePin11Pins 450 FourOnePin11t450 = true := by decide +kernel
theorem FourOnePin11Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 468 :=
  appendChunk h hs (FourOnePin11Prefix450 h hs) FourOnePin11pass450
private def FourOnePin11t468 : Array Tag := #[.twoTriples 0 2 14 73,.sameBlock 0 3 14,.sameBlock 0 3 34,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 192,.twoTriples 0 3 14 37,.twoTriples 0 3 14 73,.sameBlock 1 2 34]
private theorem FourOnePin11pass468 : chunk FourOnePin11.db FourOnePin11Pins 468 FourOnePin11t468 = true := by decide +kernel
theorem FourOnePin11Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 486 :=
  appendChunk h hs (FourOnePin11Prefix468 h hs) FourOnePin11pass468
private def FourOnePin11t486 : Array Tag := #[.sameBlock 1 2 37,.sameBlock 1 2 40,.sameBlock 1 2 66,.sameBlock 1 2 68,.sameBlock 1 2 73,.sameBlock 1 2 96,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 528,.twoTriples 1 2 14 19,.twoTriples 1 2 14 37,.twoTriples 1 2 37 14,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73]
private theorem FourOnePin11pass486 : chunk FourOnePin11.db FourOnePin11Pins 486 FourOnePin11t486 = true := by decide +kernel
theorem FourOnePin11Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 504 :=
  appendChunk h hs (FourOnePin11Prefix486 h hs) FourOnePin11pass486
private def FourOnePin11t504 : Array Tag := #[.twoTriples 1 2 73 19,.twoTriples 1 2 73 37,.sameBlock 1 3 34,.sameBlock 1 3 40,.sameBlock 1 3 66,.sameBlock 1 3 68,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 130,.sameBlock 1 3 132,.sameBlock 1 3 136,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 528,.twoTriples 1 3 14 19,.twoTriples 1 3 14 37,.twoTriples 1 3 14 73,.twoTriples 1 3 37 14]
private theorem FourOnePin11pass504 : chunk FourOnePin11.db FourOnePin11Pins 504 FourOnePin11t504 = true := by decide +kernel
theorem FourOnePin11Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 522 :=
  appendChunk h hs (FourOnePin11Prefix504 h hs) FourOnePin11pass504
private def FourOnePin11t522 : Array Tag := #[.twoTriples 1 3 37 19,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 20,.sameBlock 2 3 34,.sameBlock 2 3 40,.sameBlock 2 3 48,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 96,.sameBlock 2 3 640,.twoTriples 2 3 14 73,.twoTriples 2 3 19 14,.twoTriples 2 3 19 37,.twoTriples 2 3 19 73,.twoTriples 2 3 37 14,.twoTriples 2 3 37 19,.twoTriples 2 3 37 73]
private theorem FourOnePin11pass522 : chunk FourOnePin11.db FourOnePin11Pins 522 FourOnePin11t522 = true := by decide +kernel
theorem FourOnePin11Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 540 :=
  appendChunk h hs (FourOnePin11Prefix522 h hs) FourOnePin11pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
