import F2426CapQ9C176
import F2426CapQ9C177
import F2426CapQ9C178
import F2426CapQ9C179
import F2426CapQ9C180
import F2426CapQ9C181
import F2426CapQ9C182
import F2426CapQ9C183
import F2426CapQ9Join21

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough15456 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 15456 := by
  have p528 : Prefix (block B S) G m 14784 := prefixThrough14784 coh sub hslots
  have p529 : Prefix (block B S) G m 14812 := extend_exact size_eq exactE coh sub hslots p528 test528
  have p530 : Prefix (block B S) G m 14840 := extend_exact size_eq exactE coh sub hslots p529 test529
  have p531 : Prefix (block B S) G m 14868 := extend_exact size_eq exactE coh sub hslots p530 test530
  have p532 : Prefix (block B S) G m 14896 := extend_exact size_eq exactE coh sub hslots p531 test531
  have p533 : Prefix (block B S) G m 14924 := extend_exact size_eq exactE coh sub hslots p532 test532
  have p534 : Prefix (block B S) G m 14952 := extend_exact size_eq exactE coh sub hslots p533 test533
  have p535 : Prefix (block B S) G m 14980 := extend_exact size_eq exactE coh sub hslots p534 test534
  have p536 : Prefix (block B S) G m 15008 := extend_exact size_eq exactE coh sub hslots p535 test535
  have p537 : Prefix (block B S) G m 15036 := extend_exact size_eq exactE coh sub hslots p536 test536
  have p538 : Prefix (block B S) G m 15064 := extend_exact size_eq exactE coh sub hslots p537 test537
  have p539 : Prefix (block B S) G m 15092 := extend_exact size_eq exactE coh sub hslots p538 test538
  have p540 : Prefix (block B S) G m 15120 := extend_exact size_eq exactE coh sub hslots p539 test539
  have p541 : Prefix (block B S) G m 15148 := extend_exact size_eq exactE coh sub hslots p540 test540
  have p542 : Prefix (block B S) G m 15176 := extend_exact size_eq exactE coh sub hslots p541 test541
  have p543 : Prefix (block B S) G m 15204 := extend_exact size_eq exactE coh sub hslots p542 test542
  have p544 : Prefix (block B S) G m 15232 := extend_exact size_eq exactE coh sub hslots p543 test543
  have p545 : Prefix (block B S) G m 15260 := extend_exact size_eq exactE coh sub hslots p544 test544
  have p546 : Prefix (block B S) G m 15288 := extend_exact size_eq exactE coh sub hslots p545 test545
  have p547 : Prefix (block B S) G m 15316 := extend_exact size_eq exactE coh sub hslots p546 test546
  have p548 : Prefix (block B S) G m 15344 := extend_exact size_eq exactE coh sub hslots p547 test547
  have p549 : Prefix (block B S) G m 15372 := extend_exact size_eq exactE coh sub hslots p548 test548
  have p550 : Prefix (block B S) G m 15400 := extend_exact size_eq exactE coh sub hslots p549 test549
  have p551 : Prefix (block B S) G m 15428 := extend_exact size_eq exactE coh sub hslots p550 test550
  have p552 : Prefix (block B S) G m 15456 := extend_exact size_eq exactE coh sub hslots p551 test551
  exact p552
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
