import Fano2427Route201
import Fano2427Route202
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r203 : List Record := r201++r202
theorem src203 : r203.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18, 34, 66, 12]++·) := joinRaw src201 src202
theorem chk203 : r203.all okA=true := joinOK chk201 chk202
end ShanDenseSearch.Fano2427Design
