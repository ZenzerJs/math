import Fano2427Route005
import Fano2427Route006
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r7 : List Record := r5++r6
theorem src7 : r7.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 34, 12]++·) := joinRaw src5 src6
theorem chk7 : r7.all okA=true := joinOK chk5 chk6
end ShanDenseSearch.Fano2427Design
