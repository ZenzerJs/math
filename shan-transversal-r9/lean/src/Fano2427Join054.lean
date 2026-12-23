import Fano2427Route052
import Fano2427Route053
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r54 : List Record := r52++r53
theorem src54 : r54.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 34, 66]++·) := joinRaw src52 src53
theorem chk54 : r54.all okA=true := joinOK chk52 chk53
end ShanDenseSearch.Fano2427Design
