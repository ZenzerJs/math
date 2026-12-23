import Fano2427Route084
import Fano2427Route085
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r86 : List Record := r84++r85
theorem src86 : r86.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 18, 34, 66]++·) := joinRaw src84 src85
theorem chk86 : r86.all okA=true := joinOK chk84 chk85
end ShanDenseSearch.Fano2427Design
