import F2426CapQ8C16
import F2426CapQ8C17
import F2426CapQ8C18
import F2426CapQ8C19
import F2426CapQ8C20
import F2426CapQ8C21
import F2426CapQ8C22
import F2426CapQ8C23
import F2426CapQ8Join1

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough2880 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 2880 := by
  have p48 : Prefix (block B S) G m 1920 := prefixThrough1920 coh sub hslots
  have p49 : Prefix (block B S) G m 1960 := extend_exact size_eq exactE coh sub hslots p48 test48
  have p50 : Prefix (block B S) G m 2000 := extend_exact size_eq exactE coh sub hslots p49 test49
  have p51 : Prefix (block B S) G m 2040 := extend_exact size_eq exactE coh sub hslots p50 test50
  have p52 : Prefix (block B S) G m 2080 := extend_exact size_eq exactE coh sub hslots p51 test51
  have p53 : Prefix (block B S) G m 2120 := extend_exact size_eq exactE coh sub hslots p52 test52
  have p54 : Prefix (block B S) G m 2160 := extend_exact size_eq exactE coh sub hslots p53 test53
  have p55 : Prefix (block B S) G m 2200 := extend_exact size_eq exactE coh sub hslots p54 test54
  have p56 : Prefix (block B S) G m 2240 := extend_exact size_eq exactE coh sub hslots p55 test55
  have p57 : Prefix (block B S) G m 2280 := extend_exact size_eq exactE coh sub hslots p56 test56
  have p58 : Prefix (block B S) G m 2320 := extend_exact size_eq exactE coh sub hslots p57 test57
  have p59 : Prefix (block B S) G m 2360 := extend_exact size_eq exactE coh sub hslots p58 test58
  have p60 : Prefix (block B S) G m 2400 := extend_exact size_eq exactE coh sub hslots p59 test59
  have p61 : Prefix (block B S) G m 2440 := extend_exact size_eq exactE coh sub hslots p60 test60
  have p62 : Prefix (block B S) G m 2480 := extend_exact size_eq exactE coh sub hslots p61 test61
  have p63 : Prefix (block B S) G m 2520 := extend_exact size_eq exactE coh sub hslots p62 test62
  have p64 : Prefix (block B S) G m 2560 := extend_exact size_eq exactE coh sub hslots p63 test63
  have p65 : Prefix (block B S) G m 2600 := extend_exact size_eq exactE coh sub hslots p64 test64
  have p66 : Prefix (block B S) G m 2640 := extend_exact size_eq exactE coh sub hslots p65 test65
  have p67 : Prefix (block B S) G m 2680 := extend_exact size_eq exactE coh sub hslots p66 test66
  have p68 : Prefix (block B S) G m 2720 := extend_exact size_eq exactE coh sub hslots p67 test67
  have p69 : Prefix (block B S) G m 2760 := extend_exact size_eq exactE coh sub hslots p68 test68
  have p70 : Prefix (block B S) G m 2800 := extend_exact size_eq exactE coh sub hslots p69 test69
  have p71 : Prefix (block B S) G m 2840 := extend_exact size_eq exactE coh sub hslots p70 test70
  have p72 : Prefix (block B S) G m 2880 := extend_exact size_eq exactE coh sub hslots p71 test71
  exact p72
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
