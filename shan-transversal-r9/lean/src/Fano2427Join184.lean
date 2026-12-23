import Fano2427Join182
import Fano2427Route183
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r184 : List Record := r182++r183
theorem src184 : r184.map raw = (choose 9 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33]++·) := joinRaw src182 src183
theorem chk184 : r184.all okA=true := joinOK chk182 chk183
end ShanDenseSearch.Fano2427Design
