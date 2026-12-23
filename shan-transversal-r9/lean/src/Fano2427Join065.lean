import Fano2427Join063
import Fano2427Route064
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r65 : List Record := r63++r64
theorem src65 : r65.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 18, 34, 66]++·) := joinRaw src63 src64
theorem chk65 : r65.all okA=true := joinOK chk63 chk64
end ShanDenseSearch.Fano2427Design
