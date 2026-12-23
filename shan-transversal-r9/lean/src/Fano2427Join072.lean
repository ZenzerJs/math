import Fano2427Route070
import Fano2427Route071
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r72 : List Record := r70++r71
theorem src72 : r72.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 18, 66]++·) := joinRaw src70 src71
theorem chk72 : r72.all okA=true := joinOK chk70 chk71
end ShanDenseSearch.Fano2427Design
