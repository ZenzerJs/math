import Fano2427Join124
import Fano2427Route125
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r126 : List Record := r124++r125
theorem src126 : r126.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65]++·) := joinRaw src124 src125
theorem chk126 : r126.all okA=true := joinOK chk124 chk125
end ShanDenseSearch.Fano2427Design
