import Fano2427Join218
import Fano2427Route219
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r220 : List Record := r218++r219
theorem src220 : r220.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 34]++·) := joinRaw src218 src219
theorem chk220 : r220.all okA=true := joinOK chk218 chk219
end ShanDenseSearch.Fano2427Design
