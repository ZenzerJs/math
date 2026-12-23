import Fano2427Join088
import Fano2427Route089
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r90 : List Record := r88++r89
theorem src90 : r90.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 18]++·) := joinRaw src88 src89
theorem chk90 : r90.all okA=true := joinOK chk88 chk89
end ShanDenseSearch.Fano2427Design
