import F2426CapQ9C192
import F2426CapQ9C193
import F2426CapQ9C194
import F2426CapQ9C195
import F2426CapQ9C196
import F2426CapQ9C197
import F2426CapQ9C198
import F2426CapQ9C199
import F2426CapQ9Join23

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough16800 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 16800 := by
  have p576 : Prefix (block B S) G m 16128 := prefixThrough16128 coh sub hslots
  have p577 : Prefix (block B S) G m 16156 := extend_exact size_eq exactE coh sub hslots p576 test576
  have p578 : Prefix (block B S) G m 16184 := extend_exact size_eq exactE coh sub hslots p577 test577
  have p579 : Prefix (block B S) G m 16212 := extend_exact size_eq exactE coh sub hslots p578 test578
  have p580 : Prefix (block B S) G m 16240 := extend_exact size_eq exactE coh sub hslots p579 test579
  have p581 : Prefix (block B S) G m 16268 := extend_exact size_eq exactE coh sub hslots p580 test580
  have p582 : Prefix (block B S) G m 16296 := extend_exact size_eq exactE coh sub hslots p581 test581
  have p583 : Prefix (block B S) G m 16324 := extend_exact size_eq exactE coh sub hslots p582 test582
  have p584 : Prefix (block B S) G m 16352 := extend_exact size_eq exactE coh sub hslots p583 test583
  have p585 : Prefix (block B S) G m 16380 := extend_exact size_eq exactE coh sub hslots p584 test584
  have p586 : Prefix (block B S) G m 16408 := extend_exact size_eq exactE coh sub hslots p585 test585
  have p587 : Prefix (block B S) G m 16436 := extend_exact size_eq exactE coh sub hslots p586 test586
  have p588 : Prefix (block B S) G m 16464 := extend_exact size_eq exactE coh sub hslots p587 test587
  have p589 : Prefix (block B S) G m 16492 := extend_exact size_eq exactE coh sub hslots p588 test588
  have p590 : Prefix (block B S) G m 16520 := extend_exact size_eq exactE coh sub hslots p589 test589
  have p591 : Prefix (block B S) G m 16548 := extend_exact size_eq exactE coh sub hslots p590 test590
  have p592 : Prefix (block B S) G m 16576 := extend_exact size_eq exactE coh sub hslots p591 test591
  have p593 : Prefix (block B S) G m 16604 := extend_exact size_eq exactE coh sub hslots p592 test592
  have p594 : Prefix (block B S) G m 16632 := extend_exact size_eq exactE coh sub hslots p593 test593
  have p595 : Prefix (block B S) G m 16660 := extend_exact size_eq exactE coh sub hslots p594 test594
  have p596 : Prefix (block B S) G m 16688 := extend_exact size_eq exactE coh sub hslots p595 test595
  have p597 : Prefix (block B S) G m 16716 := extend_exact size_eq exactE coh sub hslots p596 test596
  have p598 : Prefix (block B S) G m 16744 := extend_exact size_eq exactE coh sub hslots p597 test597
  have p599 : Prefix (block B S) G m 16772 := extend_exact size_eq exactE coh sub hslots p598 test598
  have p600 : Prefix (block B S) G m 16800 := extend_exact size_eq exactE coh sub hslots p599 test599
  exact p600
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
