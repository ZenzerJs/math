import Fano2427Route001
import Fano2427Route002
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r3 : List Record := r1++r2
theorem src3 : r3.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 34, 66]++·) := joinRaw src1 src2
theorem chk3 : r3.all okA=true := joinOK chk1 chk2
end ShanDenseSearch.Fano2427Design
