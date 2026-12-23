import Fano2427Route016
import Fano2427Route017
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r18 : List Record := r16++r17
theorem src18 : r18.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18]++·) := joinRaw src16 src17
theorem chk18 : r18.all okA=true := joinOK chk16 chk17
end ShanDenseSearch.Fano2427Design
