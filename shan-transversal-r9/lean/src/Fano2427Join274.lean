import Fano2427Join272
import Fano2427Route273
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r274 : List Record := r272++r273
theorem src274 : r274.map raw = (choose 11 [33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([]++·) := joinRaw src272 src273
theorem chk274 : r274.all okA=true := joinOK chk272 chk273
end ShanDenseSearch.Fano2427Design
