import F2426CapQ9C168
import F2426CapQ9C169
import F2426CapQ9C170
import F2426CapQ9C171
import F2426CapQ9C172
import F2426CapQ9C173
import F2426CapQ9C174
import F2426CapQ9C175
import F2426CapQ9Join20

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough14784 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 14784 := by
  have p504 : Prefix (block B S) G m 14112 := prefixThrough14112 coh sub hslots
  have p505 : Prefix (block B S) G m 14140 := extend_exact size_eq exactE coh sub hslots p504 test504
  have p506 : Prefix (block B S) G m 14168 := extend_exact size_eq exactE coh sub hslots p505 test505
  have p507 : Prefix (block B S) G m 14196 := extend_exact size_eq exactE coh sub hslots p506 test506
  have p508 : Prefix (block B S) G m 14224 := extend_exact size_eq exactE coh sub hslots p507 test507
  have p509 : Prefix (block B S) G m 14252 := extend_exact size_eq exactE coh sub hslots p508 test508
  have p510 : Prefix (block B S) G m 14280 := extend_exact size_eq exactE coh sub hslots p509 test509
  have p511 : Prefix (block B S) G m 14308 := extend_exact size_eq exactE coh sub hslots p510 test510
  have p512 : Prefix (block B S) G m 14336 := extend_exact size_eq exactE coh sub hslots p511 test511
  have p513 : Prefix (block B S) G m 14364 := extend_exact size_eq exactE coh sub hslots p512 test512
  have p514 : Prefix (block B S) G m 14392 := extend_exact size_eq exactE coh sub hslots p513 test513
  have p515 : Prefix (block B S) G m 14420 := extend_exact size_eq exactE coh sub hslots p514 test514
  have p516 : Prefix (block B S) G m 14448 := extend_exact size_eq exactE coh sub hslots p515 test515
  have p517 : Prefix (block B S) G m 14476 := extend_exact size_eq exactE coh sub hslots p516 test516
  have p518 : Prefix (block B S) G m 14504 := extend_exact size_eq exactE coh sub hslots p517 test517
  have p519 : Prefix (block B S) G m 14532 := extend_exact size_eq exactE coh sub hslots p518 test518
  have p520 : Prefix (block B S) G m 14560 := extend_exact size_eq exactE coh sub hslots p519 test519
  have p521 : Prefix (block B S) G m 14588 := extend_exact size_eq exactE coh sub hslots p520 test520
  have p522 : Prefix (block B S) G m 14616 := extend_exact size_eq exactE coh sub hslots p521 test521
  have p523 : Prefix (block B S) G m 14644 := extend_exact size_eq exactE coh sub hslots p522 test522
  have p524 : Prefix (block B S) G m 14672 := extend_exact size_eq exactE coh sub hslots p523 test523
  have p525 : Prefix (block B S) G m 14700 := extend_exact size_eq exactE coh sub hslots p524 test524
  have p526 : Prefix (block B S) G m 14728 := extend_exact size_eq exactE coh sub hslots p525 test525
  have p527 : Prefix (block B S) G m 14756 := extend_exact size_eq exactE coh sub hslots p526 test526
  have p528 : Prefix (block B S) G m 14784 := extend_exact size_eq exactE coh sub hslots p527 test527
  exact p528
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
