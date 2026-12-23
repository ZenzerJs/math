import F2426CapQ10C8
import F2426CapQ10C9
import F2426CapQ10C10
import F2426CapQ10C11
import F2426CapQ10C12
import F2426CapQ10C13
import F2426CapQ10C14
import F2426CapQ10C15
import F2426CapQ10Join0

namespace ShanDenseSearch.Fano2426Cap012.F2426CapQ10
open Fano2424.DAG Fano2424.Fast Fano13 Fano12 Fano2426Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem prefixThrough2688 {G : List Mask} (coh : Coherent 4 G)
    (sub : Fano2424.seed ⊆ G) (hslots : H7 (block B S) G) : Prefix (block B S) G m 2688 := by
  have p24 : Prefix (block B S) G m 1344 := prefixThrough1344 coh sub hslots
  have p25 : Prefix (block B S) G m 1400 := extend_exact size_eq exactE coh sub hslots p24 test24
  have p26 : Prefix (block B S) G m 1456 := extend_exact size_eq exactE coh sub hslots p25 test25
  have p27 : Prefix (block B S) G m 1512 := extend_exact size_eq exactE coh sub hslots p26 test26
  have p28 : Prefix (block B S) G m 1568 := extend_exact size_eq exactE coh sub hslots p27 test27
  have p29 : Prefix (block B S) G m 1624 := extend_exact size_eq exactE coh sub hslots p28 test28
  have p30 : Prefix (block B S) G m 1680 := extend_exact size_eq exactE coh sub hslots p29 test29
  have p31 : Prefix (block B S) G m 1736 := extend_exact size_eq exactE coh sub hslots p30 test30
  have p32 : Prefix (block B S) G m 1792 := extend_exact size_eq exactE coh sub hslots p31 test31
  have p33 : Prefix (block B S) G m 1848 := extend_exact size_eq exactE coh sub hslots p32 test32
  have p34 : Prefix (block B S) G m 1904 := extend_exact size_eq exactE coh sub hslots p33 test33
  have p35 : Prefix (block B S) G m 1960 := extend_exact size_eq exactE coh sub hslots p34 test34
  have p36 : Prefix (block B S) G m 2016 := extend_exact size_eq exactE coh sub hslots p35 test35
  have p37 : Prefix (block B S) G m 2072 := extend_exact size_eq exactE coh sub hslots p36 test36
  have p38 : Prefix (block B S) G m 2128 := extend_exact size_eq exactE coh sub hslots p37 test37
  have p39 : Prefix (block B S) G m 2184 := extend_exact size_eq exactE coh sub hslots p38 test38
  have p40 : Prefix (block B S) G m 2240 := extend_exact size_eq exactE coh sub hslots p39 test39
  have p41 : Prefix (block B S) G m 2296 := extend_exact size_eq exactE coh sub hslots p40 test40
  have p42 : Prefix (block B S) G m 2352 := extend_exact size_eq exactE coh sub hslots p41 test41
  have p43 : Prefix (block B S) G m 2408 := extend_exact size_eq exactE coh sub hslots p42 test42
  have p44 : Prefix (block B S) G m 2464 := extend_exact size_eq exactE coh sub hslots p43 test43
  have p45 : Prefix (block B S) G m 2520 := extend_exact size_eq exactE coh sub hslots p44 test44
  have p46 : Prefix (block B S) G m 2576 := extend_exact size_eq exactE coh sub hslots p45 test45
  have p47 : Prefix (block B S) G m 2632 := extend_exact size_eq exactE coh sub hslots p46 test46
  have p48 : Prefix (block B S) G m 2688 := extend_exact size_eq exactE coh sub hslots p47 test47
  exact p48
end ShanDenseSearch.Fano2426Cap012.F2426CapQ10
