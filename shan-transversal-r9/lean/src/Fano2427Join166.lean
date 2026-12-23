import Fano2427Route164
import Fano2427Route165
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r166 : List Record := r164++r165
theorem src166 : r166.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 18, 34, 66]++·) := joinRaw src164 src165
theorem chk166 : r166.all okA=true := joinOK chk164 chk165
end ShanDenseSearch.Fano2427Design
