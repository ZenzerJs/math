import Fano2427Join212
import Fano2427Route213
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r214 : List Record := r212++r213
theorem src214 : r214.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18]++·) := joinRaw src212 src213
theorem chk214 : r214.all okA=true := joinOK chk212 chk213
end ShanDenseSearch.Fano2427Design
