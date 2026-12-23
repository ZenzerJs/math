import F2426CapQ9C200
import F2426CapQ9C201
import F2426CapQ9C202
import F2426CapQ9C203
import F2426CapQ9C204
import F2426CapQ9C205
import F2426CapQ9C206
import F2426CapQ9C207
import F2426CapQ9Join24

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough17472 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 17472 := by
  have p600 : Prefix (block B S) G m 16800 := prefixThrough16800 coh sub hslots
  have p601 : Prefix (block B S) G m 16828 := extend_exact size_eq exactE coh sub hslots p600 test600
  have p602 : Prefix (block B S) G m 16856 := extend_exact size_eq exactE coh sub hslots p601 test601
  have p603 : Prefix (block B S) G m 16884 := extend_exact size_eq exactE coh sub hslots p602 test602
  have p604 : Prefix (block B S) G m 16912 := extend_exact size_eq exactE coh sub hslots p603 test603
  have p605 : Prefix (block B S) G m 16940 := extend_exact size_eq exactE coh sub hslots p604 test604
  have p606 : Prefix (block B S) G m 16968 := extend_exact size_eq exactE coh sub hslots p605 test605
  have p607 : Prefix (block B S) G m 16996 := extend_exact size_eq exactE coh sub hslots p606 test606
  have p608 : Prefix (block B S) G m 17024 := extend_exact size_eq exactE coh sub hslots p607 test607
  have p609 : Prefix (block B S) G m 17052 := extend_exact size_eq exactE coh sub hslots p608 test608
  have p610 : Prefix (block B S) G m 17080 := extend_exact size_eq exactE coh sub hslots p609 test609
  have p611 : Prefix (block B S) G m 17108 := extend_exact size_eq exactE coh sub hslots p610 test610
  have p612 : Prefix (block B S) G m 17136 := extend_exact size_eq exactE coh sub hslots p611 test611
  have p613 : Prefix (block B S) G m 17164 := extend_exact size_eq exactE coh sub hslots p612 test612
  have p614 : Prefix (block B S) G m 17192 := extend_exact size_eq exactE coh sub hslots p613 test613
  have p615 : Prefix (block B S) G m 17220 := extend_exact size_eq exactE coh sub hslots p614 test614
  have p616 : Prefix (block B S) G m 17248 := extend_exact size_eq exactE coh sub hslots p615 test615
  have p617 : Prefix (block B S) G m 17276 := extend_exact size_eq exactE coh sub hslots p616 test616
  have p618 : Prefix (block B S) G m 17304 := extend_exact size_eq exactE coh sub hslots p617 test617
  have p619 : Prefix (block B S) G m 17332 := extend_exact size_eq exactE coh sub hslots p618 test618
  have p620 : Prefix (block B S) G m 17360 := extend_exact size_eq exactE coh sub hslots p619 test619
  have p621 : Prefix (block B S) G m 17388 := extend_exact size_eq exactE coh sub hslots p620 test620
  have p622 : Prefix (block B S) G m 17416 := extend_exact size_eq exactE coh sub hslots p621 test621
  have p623 : Prefix (block B S) G m 17444 := extend_exact size_eq exactE coh sub hslots p622 test622
  have p624 : Prefix (block B S) G m 17472 := extend_exact size_eq exactE coh sub hslots p623 test623
  exact p624
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
