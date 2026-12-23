import Fano2427Join013
import Fano2427Route014
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r15 : List Record := r13++r14
theorem src15 : r15.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 66]++·) := joinRaw src13 src14
theorem chk15 : r15.all okA=true := joinOK chk13 chk14
end ShanDenseSearch.Fano2427Design
