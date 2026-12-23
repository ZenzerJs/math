import Fano2427Join250
import Fano2427Route251
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r252 : List Record := r250++r251
theorem src252 : r252.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 65, 10, 18]++·) := joinRaw src250 src251
theorem chk252 : r252.all okA=true := joinOK chk250 chk251
end ShanDenseSearch.Fano2427Design
