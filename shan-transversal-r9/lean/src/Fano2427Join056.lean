import Fano2427Join054
import Fano2427Route055
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r56 : List Record := r54++r55
theorem src56 : r56.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 34]++·) := joinRaw src54 src55
theorem chk56 : r56.all okA=true := joinOK chk54 chk55
end ShanDenseSearch.Fano2427Design
