import Fano2427Join205
import Fano2427Join208
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r209 : List Record := r205++r208
theorem src209 : r209.map raw = (choose 5 [66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18, 34]++·) := joinRaw src205 src208
theorem chk209 : r209.all okA=true := joinOK chk205 chk208
end ShanDenseSearch.Fano2427Design
