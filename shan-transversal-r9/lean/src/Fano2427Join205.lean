import Fano2427Join203
import Fano2427Route204
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r205 : List Record := r203++r204
theorem src205 : r205.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18, 34, 66]++·) := joinRaw src203 src204
theorem chk205 : r205.all okA=true := joinOK chk203 chk204
end ShanDenseSearch.Fano2427Design
