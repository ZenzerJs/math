import Fano2427Join032
import Fano2427Route033
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r34 : List Record := r32++r33
theorem src34 : r34.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10]++·) := joinRaw src32 src33
theorem chk34 : r34.all okA=true := joinOK chk32 chk33
end ShanDenseSearch.Fano2427Design
