import MinCore
namespace Fmin
open Friedman201810
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem s544 : scan 544 = false := by decide +kernel
theorem s545 : scan 545 = false := by decide +kernel
end Fmin
