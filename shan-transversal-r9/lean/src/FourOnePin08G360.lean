import FourOnePin08G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin08t360 : Array Tag := #[.sameRow 3 20 24,.sameRow 3 20 37,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 80,.sameRow 3 24 136,.sameRow 3 24 144,.sameRow 3 34 37,.sameRow 3 34 66,.sameRow 3 34 96,.sameRow 3 34 130,.sameRow 3 37 40]
private theorem FourOnePin08pass360 : chunk FourOnePin08.db FourOnePin08Pins 360 FourOnePin08t360 = true := by decide +kernel
theorem FourOnePin08Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 378 :=
  appendChunk h hs (FourOnePin08Prefix360 h hs) FourOnePin08pass360
private def FourOnePin08t378 : Array Tag := #[.sameRow 3 37 48,.sameRow 3 37 68,.sameRow 3 37 73,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 160,.sameRow 3 40 48,.sameRow 3 40 73,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 160,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 144,.sameRow 3 48 160,.sameRow 3 66 96,.sameRow 3 66 130,.sameRow 3 66 192]
private theorem FourOnePin08pass378 : chunk FourOnePin08.db FourOnePin08Pins 378 FourOnePin08t378 = true := by decide +kernel
theorem FourOnePin08Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 396 :=
  appendChunk h hs (FourOnePin08Prefix378 h hs) FourOnePin08pass378
private def FourOnePin08t396 : Array Tag := #[.sameRow 3 68 73,.sameRow 3 68 80,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 73 96,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 80 96,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 96 160,.sameRow 3 96 192,.sameRow 3 130 132,.sameRow 3 130 192,.sameRow 3 132 136,.sameRow 3 132 144,.sameRow 3 132 160]
private theorem FourOnePin08pass396 : chunk FourOnePin08.db FourOnePin08Pins 396 FourOnePin08t396 = true := by decide +kernel
theorem FourOnePin08Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 414 :=
  appendChunk h hs (FourOnePin08Prefix396 h hs) FourOnePin08pass396
private def FourOnePin08t414 : Array Tag := #[.sameRow 3 132 192,.sameRow 3 136 144,.sameRow 3 136 160,.sameRow 3 136 192,.sameRow 3 144 160,.sameRow 3 144 192,.sameRow 3 160 192,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768,.sameRow 3 288 768,.sameRow 3 320 768,.sameRow 3 384 768,.sameRow 3 516 768,.sameRow 3 520 768,.sameRow 3 528 768,.sameRow 3 544 768]
private theorem FourOnePin08pass414 : chunk FourOnePin08.db FourOnePin08Pins 414 FourOnePin08t414 = true := by decide +kernel
theorem FourOnePin08Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 432 :=
  appendChunk h hs (FourOnePin08Prefix414 h hs) FourOnePin08pass414
private def FourOnePin08t432 : Array Tag := #[.sameRow 3 576 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 68,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320]
private theorem FourOnePin08pass432 : chunk FourOnePin08.db FourOnePin08Pins 432 FourOnePin08t432 = true := by decide +kernel
theorem FourOnePin08Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 450 :=
  appendChunk h hs (FourOnePin08Prefix432 h hs) FourOnePin08pass432
private def FourOnePin08t450 : Array Tag := #[.sameBlock 0 1 384,.twoTriples 0 1 14 37,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 34,.sameBlock 0 2 40,.sameBlock 0 2 48,.sameBlock 0 2 66,.sameBlock 0 2 68,.sameBlock 0 2 96,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.twoTriples 0 2 14 19,.twoTriples 0 2 14 37]
private theorem FourOnePin08pass450 : chunk FourOnePin08.db FourOnePin08Pins 450 FourOnePin08t450 = true := by decide +kernel
theorem FourOnePin08Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 468 :=
  appendChunk h hs (FourOnePin08Prefix450 h hs) FourOnePin08pass450
private def FourOnePin08t468 : Array Tag := #[.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 34,.sameBlock 0 3 40,.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 192,.twoTriples 0 3 14 19,.twoTriples 0 3 14 37,.twoTriples 0 3 14 73,.sameBlock 1 2 20]
private theorem FourOnePin08pass468 : chunk FourOnePin08.db FourOnePin08Pins 468 FourOnePin08t468 = true := by decide +kernel
theorem FourOnePin08Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 486 :=
  appendChunk h hs (FourOnePin08Prefix468 h hs) FourOnePin08pass468
private def FourOnePin08t486 : Array Tag := #[.sameBlock 1 2 24,.sameBlock 1 2 37,.sameBlock 1 2 40,.sameBlock 1 2 48,.sameBlock 1 2 68,.sameBlock 1 2 96,.sameBlock 1 2 257,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 514,.twoTriples 1 2 37 14,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.twoTriples 1 2 73 19,.twoTriples 1 2 73 37]
private theorem FourOnePin08pass486 : chunk FourOnePin08.db FourOnePin08Pins 486 FourOnePin08t486 = true := by decide +kernel
theorem FourOnePin08Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 504 :=
  appendChunk h hs (FourOnePin08Prefix486 h hs) FourOnePin08pass486
private def FourOnePin08t504 : Array Tag := #[.sameBlock 1 3 20,.sameBlock 1 3 24,.sameBlock 1 3 37,.sameBlock 1 3 40,.sameBlock 1 3 48,.sameBlock 1 3 68,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 132,.sameBlock 1 3 136,.sameBlock 1 3 144,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 514,.twoTriples 1 3 37 14,.twoTriples 1 3 37 19,.twoTriples 1 3 73 19]
private theorem FourOnePin08pass504 : chunk FourOnePin08.db FourOnePin08Pins 504 FourOnePin08t504 = true := by decide +kernel
theorem FourOnePin08Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 522 :=
  appendChunk h hs (FourOnePin08Prefix504 h hs) FourOnePin08pass504
private def FourOnePin08t522 : Array Tag := #[.twoTriples 1 3 73 37,.sameBlock 2 3 19,.sameBlock 2 3 20,.sameBlock 2 3 24,.sameBlock 2 3 34,.sameBlock 2 3 40,.sameBlock 2 3 48,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 96,.sameBlock 2 3 640,.twoTriples 2 3 14 19,.twoTriples 2 3 14 37,.twoTriples 2 3 19 14,.twoTriples 2 3 19 37,.twoTriples 2 3 19 73,.twoTriples 2 3 37 19,.twoTriples 2 3 73 19]
private theorem FourOnePin08pass522 : chunk FourOnePin08.db FourOnePin08Pins 522 FourOnePin08t522 = true := by decide +kernel
theorem FourOnePin08Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 540 :=
  appendChunk h hs (FourOnePin08Prefix522 h hs) FourOnePin08pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
