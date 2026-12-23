import F2426CapQ8C8
import F2426CapQ8C9
import F2426CapQ8C10
import F2426CapQ8C11
import F2426CapQ8C12
import F2426CapQ8C13
import F2426CapQ8C14
import F2426CapQ8C15
import F2426CapQ8Join0

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ8
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough1920 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 1920 := by
  have p24 : Prefix (block B S) G m 960 := prefixThrough960 coh sub hslots
  have p25 : Prefix (block B S) G m 1000 := extend_exact size_eq exactE coh sub hslots p24 test24
  have p26 : Prefix (block B S) G m 1040 := extend_exact size_eq exactE coh sub hslots p25 test25
  have p27 : Prefix (block B S) G m 1080 := extend_exact size_eq exactE coh sub hslots p26 test26
  have p28 : Prefix (block B S) G m 1120 := extend_exact size_eq exactE coh sub hslots p27 test27
  have p29 : Prefix (block B S) G m 1160 := extend_exact size_eq exactE coh sub hslots p28 test28
  have p30 : Prefix (block B S) G m 1200 := extend_exact size_eq exactE coh sub hslots p29 test29
  have p31 : Prefix (block B S) G m 1240 := extend_exact size_eq exactE coh sub hslots p30 test30
  have p32 : Prefix (block B S) G m 1280 := extend_exact size_eq exactE coh sub hslots p31 test31
  have p33 : Prefix (block B S) G m 1320 := extend_exact size_eq exactE coh sub hslots p32 test32
  have p34 : Prefix (block B S) G m 1360 := extend_exact size_eq exactE coh sub hslots p33 test33
  have p35 : Prefix (block B S) G m 1400 := extend_exact size_eq exactE coh sub hslots p34 test34
  have p36 : Prefix (block B S) G m 1440 := extend_exact size_eq exactE coh sub hslots p35 test35
  have p37 : Prefix (block B S) G m 1480 := extend_exact size_eq exactE coh sub hslots p36 test36
  have p38 : Prefix (block B S) G m 1520 := extend_exact size_eq exactE coh sub hslots p37 test37
  have p39 : Prefix (block B S) G m 1560 := extend_exact size_eq exactE coh sub hslots p38 test38
  have p40 : Prefix (block B S) G m 1600 := extend_exact size_eq exactE coh sub hslots p39 test39
  have p41 : Prefix (block B S) G m 1640 := extend_exact size_eq exactE coh sub hslots p40 test40
  have p42 : Prefix (block B S) G m 1680 := extend_exact size_eq exactE coh sub hslots p41 test41
  have p43 : Prefix (block B S) G m 1720 := extend_exact size_eq exactE coh sub hslots p42 test42
  have p44 : Prefix (block B S) G m 1760 := extend_exact size_eq exactE coh sub hslots p43 test43
  have p45 : Prefix (block B S) G m 1800 := extend_exact size_eq exactE coh sub hslots p44 test44
  have p46 : Prefix (block B S) G m 1840 := extend_exact size_eq exactE coh sub hslots p45 test45
  have p47 : Prefix (block B S) G m 1880 := extend_exact size_eq exactE coh sub hslots p46 test46
  have p48 : Prefix (block B S) G m 1920 := extend_exact size_eq exactE coh sub hslots p47 test47
  exact p48
end ShanDenseSearch.Fano2426Cap012.F2426CapQ8
