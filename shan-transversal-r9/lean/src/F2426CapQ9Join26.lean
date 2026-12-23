import F2426CapQ9C208
import F2426CapQ9C209
import F2426CapQ9C210
import F2426CapQ9C211
import F2426CapQ9C212
import F2426CapQ9C213
import F2426CapQ9C214
import F2426CapQ9C215
import F2426CapQ9Join25

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough18144 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 18144 := by
  have p624 : Prefix (block B S) G m 17472 := prefixThrough17472 coh sub hslots
  have p625 : Prefix (block B S) G m 17500 := extend_exact size_eq exactE coh sub hslots p624 test624
  have p626 : Prefix (block B S) G m 17528 := extend_exact size_eq exactE coh sub hslots p625 test625
  have p627 : Prefix (block B S) G m 17556 := extend_exact size_eq exactE coh sub hslots p626 test626
  have p628 : Prefix (block B S) G m 17584 := extend_exact size_eq exactE coh sub hslots p627 test627
  have p629 : Prefix (block B S) G m 17612 := extend_exact size_eq exactE coh sub hslots p628 test628
  have p630 : Prefix (block B S) G m 17640 := extend_exact size_eq exactE coh sub hslots p629 test629
  have p631 : Prefix (block B S) G m 17668 := extend_exact size_eq exactE coh sub hslots p630 test630
  have p632 : Prefix (block B S) G m 17696 := extend_exact size_eq exactE coh sub hslots p631 test631
  have p633 : Prefix (block B S) G m 17724 := extend_exact size_eq exactE coh sub hslots p632 test632
  have p634 : Prefix (block B S) G m 17752 := extend_exact size_eq exactE coh sub hslots p633 test633
  have p635 : Prefix (block B S) G m 17780 := extend_exact size_eq exactE coh sub hslots p634 test634
  have p636 : Prefix (block B S) G m 17808 := extend_exact size_eq exactE coh sub hslots p635 test635
  have p637 : Prefix (block B S) G m 17836 := extend_exact size_eq exactE coh sub hslots p636 test636
  have p638 : Prefix (block B S) G m 17864 := extend_exact size_eq exactE coh sub hslots p637 test637
  have p639 : Prefix (block B S) G m 17892 := extend_exact size_eq exactE coh sub hslots p638 test638
  have p640 : Prefix (block B S) G m 17920 := extend_exact size_eq exactE coh sub hslots p639 test639
  have p641 : Prefix (block B S) G m 17948 := extend_exact size_eq exactE coh sub hslots p640 test640
  have p642 : Prefix (block B S) G m 17976 := extend_exact size_eq exactE coh sub hslots p641 test641
  have p643 : Prefix (block B S) G m 18004 := extend_exact size_eq exactE coh sub hslots p642 test642
  have p644 : Prefix (block B S) G m 18032 := extend_exact size_eq exactE coh sub hslots p643 test643
  have p645 : Prefix (block B S) G m 18060 := extend_exact size_eq exactE coh sub hslots p644 test644
  have p646 : Prefix (block B S) G m 18088 := extend_exact size_eq exactE coh sub hslots p645 test645
  have p647 : Prefix (block B S) G m 18116 := extend_exact size_eq exactE coh sub hslots p646 test646
  have p648 : Prefix (block B S) G m 18144 := extend_exact size_eq exactE coh sub hslots p647 test647
  exact p648
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
