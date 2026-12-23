import Fano2427Route174
import Fano2427Route175
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r176 : List Record := r174++r175
theorem src176 : r176.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 10, 18, 34, 66]++·) := joinRaw src174 src175
theorem chk176 : r176.all okA=true := joinOK chk174 chk175
end ShanDenseSearch.Fano2427Design
