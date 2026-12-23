import Fano2427Route216
import Fano2427Route217
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r218 : List Record := r216++r217
theorem src218 : r218.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 34, 66]++·) := joinRaw src216 src217
theorem chk218 : r218.all okA=true := joinOK chk216 chk217
end ShanDenseSearch.Fano2427Design
