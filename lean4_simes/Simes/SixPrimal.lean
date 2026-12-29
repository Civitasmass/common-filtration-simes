import Simes.SixTree
import Simes.Exact

namespace Simes.K6

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def g : Q := 41811696974956223/73277119707822000

theorem primal : checkPrimal tree g = true := by decide +kernel

def spine : HasSpine tree (129631/13410335268) :=
  ⟨.left (749163604831/2256909757696) (.right (4478401/5779201) t100
    (.left (2/5) (.left (355/542) (.mark 0 (.left (16/25) (.left (2/3)
      (.mark 1 (.mark 2 (.left (5/6) (.mark 3 (.mark 4 .tip)) t14))) t65) t114)) t132) t141)) t149,
   rfl, by decide +kernel, rfl, by decide +kernel⟩

end Simes.K6
