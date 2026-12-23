import F2426CapQ9C144
import F2426CapQ9C145
import F2426CapQ9C146
import F2426CapQ9C147
import F2426CapQ9C148
import F2426CapQ9C149
import F2426CapQ9C150
import F2426CapQ9C151
import F2426CapQ9Join17

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ9
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough12768 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 12768 := by
  have p432 : Prefix (block B S) G m 12096 := prefixThrough12096 coh sub hslots
  have p433 : Prefix (block B S) G m 12124 := extend_exact size_eq exactE coh sub hslots p432 test432
  have p434 : Prefix (block B S) G m 12152 := extend_exact size_eq exactE coh sub hslots p433 test433
  have p435 : Prefix (block B S) G m 12180 := extend_exact size_eq exactE coh sub hslots p434 test434
  have p436 : Prefix (block B S) G m 12208 := extend_exact size_eq exactE coh sub hslots p435 test435
  have p437 : Prefix (block B S) G m 12236 := extend_exact size_eq exactE coh sub hslots p436 test436
  have p438 : Prefix (block B S) G m 12264 := extend_exact size_eq exactE coh sub hslots p437 test437
  have p439 : Prefix (block B S) G m 12292 := extend_exact size_eq exactE coh sub hslots p438 test438
  have p440 : Prefix (block B S) G m 12320 := extend_exact size_eq exactE coh sub hslots p439 test439
  have p441 : Prefix (block B S) G m 12348 := extend_exact size_eq exactE coh sub hslots p440 test440
  have p442 : Prefix (block B S) G m 12376 := extend_exact size_eq exactE coh sub hslots p441 test441
  have p443 : Prefix (block B S) G m 12404 := extend_exact size_eq exactE coh sub hslots p442 test442
  have p444 : Prefix (block B S) G m 12432 := extend_exact size_eq exactE coh sub hslots p443 test443
  have p445 : Prefix (block B S) G m 12460 := extend_exact size_eq exactE coh sub hslots p444 test444
  have p446 : Prefix (block B S) G m 12488 := extend_exact size_eq exactE coh sub hslots p445 test445
  have p447 : Prefix (block B S) G m 12516 := extend_exact size_eq exactE coh sub hslots p446 test446
  have p448 : Prefix (block B S) G m 12544 := extend_exact size_eq exactE coh sub hslots p447 test447
  have p449 : Prefix (block B S) G m 12572 := extend_exact size_eq exactE coh sub hslots p448 test448
  have p450 : Prefix (block B S) G m 12600 := extend_exact size_eq exactE coh sub hslots p449 test449
  have p451 : Prefix (block B S) G m 12628 := extend_exact size_eq exactE coh sub hslots p450 test450
  have p452 : Prefix (block B S) G m 12656 := extend_exact size_eq exactE coh sub hslots p451 test451
  have p453 : Prefix (block B S) G m 12684 := extend_exact size_eq exactE coh sub hslots p452 test452
  have p454 : Prefix (block B S) G m 12712 := extend_exact size_eq exactE coh sub hslots p453 test453
  have p455 : Prefix (block B S) G m 12740 := extend_exact size_eq exactE coh sub hslots p454 test454
  have p456 : Prefix (block B S) G m 12768 := extend_exact size_eq exactE coh sub hslots p455 test455
  exact p456
end ShanDenseSearch.Fano2426Cap012.F2426CapQ9
