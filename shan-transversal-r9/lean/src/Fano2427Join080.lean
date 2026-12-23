import Fano2427Join078
import Fano2427Route079
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r80 : List Record := r78++r79
theorem src80 : r80.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 34]++·) := joinRaw src78 src79
theorem chk80 : r80.all okA=true := joinOK chk78 chk79
end ShanDenseSearch.Fano2427Design
