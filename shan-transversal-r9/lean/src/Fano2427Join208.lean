import Fano2427Route206
import Fano2427Route207
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r208 : List Record := r206++r207
theorem src208 : r208.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18, 34]++·) := joinRaw src206 src207
theorem chk208 : r208.all okA=true := joinOK chk206 chk207
end ShanDenseSearch.Fano2427Design
