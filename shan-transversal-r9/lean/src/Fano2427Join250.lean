import Fano2427Join248
import Fano2427Route249
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r250 : List Record := r248++r249
theorem src250 : r250.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 65, 10, 18, 34]++·) := joinRaw src248 src249
theorem chk250 : r250.all okA=true := joinOK chk248 chk249
end ShanDenseSearch.Fano2427Design
