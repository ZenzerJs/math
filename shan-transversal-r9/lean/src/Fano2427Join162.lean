import Fano2427Join160
import Fano2427Route161
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r162 : List Record := r160++r161
theorem src162 : r162.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10]++·) := joinRaw src160 src161
theorem chk162 : r162.all okA=true := joinOK chk160 chk161
end ShanDenseSearch.Fano2427Design
