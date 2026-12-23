import Fano2427Join240
import Fano2427Route241
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r242 : List Record := r240++r241
theorem src242 : r242.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 10]++·) := joinRaw src240 src241
theorem chk242 : r242.all okA=true := joinOK chk240 chk241
end ShanDenseSearch.Fano2427Design
