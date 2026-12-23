import Fano2427Route100
import Fano2427Route101
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r102 : List Record := r100++r101
theorem src102 : r102.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18, 34]++·) := joinRaw src100 src101
theorem chk102 : r102.all okA=true := joinOK chk100 chk101
end ShanDenseSearch.Fano2427Design
