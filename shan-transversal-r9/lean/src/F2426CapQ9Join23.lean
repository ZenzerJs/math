import F2426CapQ9C184
import F2426CapQ9C185
import F2426CapQ9C186
import F2426CapQ9C187
import F2426CapQ9C188
import F2426CapQ9C189
import F2426CapQ9C190
import F2426CapQ9C191
import F2426CapQ9Join22

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough16128 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 16128 := by
  have p552 : Prefix (block B S) G m 15456 := prefixThrough15456 coh sub hslots
  have p553 : Prefix (block B S) G m 15484 := extend_exact size_eq exactE coh sub hslots p552 test552
  have p554 : Prefix (block B S) G m 15512 := extend_exact size_eq exactE coh sub hslots p553 test553
  have p555 : Prefix (block B S) G m 15540 := extend_exact size_eq exactE coh sub hslots p554 test554
  have p556 : Prefix (block B S) G m 15568 := extend_exact size_eq exactE coh sub hslots p555 test555
  have p557 : Prefix (block B S) G m 15596 := extend_exact size_eq exactE coh sub hslots p556 test556
  have p558 : Prefix (block B S) G m 15624 := extend_exact size_eq exactE coh sub hslots p557 test557
  have p559 : Prefix (block B S) G m 15652 := extend_exact size_eq exactE coh sub hslots p558 test558
  have p560 : Prefix (block B S) G m 15680 := extend_exact size_eq exactE coh sub hslots p559 test559
  have p561 : Prefix (block B S) G m 15708 := extend_exact size_eq exactE coh sub hslots p560 test560
  have p562 : Prefix (block B S) G m 15736 := extend_exact size_eq exactE coh sub hslots p561 test561
  have p563 : Prefix (block B S) G m 15764 := extend_exact size_eq exactE coh sub hslots p562 test562
  have p564 : Prefix (block B S) G m 15792 := extend_exact size_eq exactE coh sub hslots p563 test563
  have p565 : Prefix (block B S) G m 15820 := extend_exact size_eq exactE coh sub hslots p564 test564
  have p566 : Prefix (block B S) G m 15848 := extend_exact size_eq exactE coh sub hslots p565 test565
  have p567 : Prefix (block B S) G m 15876 := extend_exact size_eq exactE coh sub hslots p566 test566
  have p568 : Prefix (block B S) G m 15904 := extend_exact size_eq exactE coh sub hslots p567 test567
  have p569 : Prefix (block B S) G m 15932 := extend_exact size_eq exactE coh sub hslots p568 test568
  have p570 : Prefix (block B S) G m 15960 := extend_exact size_eq exactE coh sub hslots p569 test569
  have p571 : Prefix (block B S) G m 15988 := extend_exact size_eq exactE coh sub hslots p570 test570
  have p572 : Prefix (block B S) G m 16016 := extend_exact size_eq exactE coh sub hslots p571 test571
  have p573 : Prefix (block B S) G m 16044 := extend_exact size_eq exactE coh sub hslots p572 test572
  have p574 : Prefix (block B S) G m 16072 := extend_exact size_eq exactE coh sub hslots p573 test573
  have p575 : Prefix (block B S) G m 16100 := extend_exact size_eq exactE coh sub hslots p574 test574
  have p576 : Prefix (block B S) G m 16128 := extend_exact size_eq exactE coh sub hslots p575 test575
  exact p576
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
