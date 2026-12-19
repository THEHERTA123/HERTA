import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n26b0 : No 26 0 18 := blockNo 26 0 18 (by decide +kernel)
theorem n26b18 : No 26 18 49 := blockNo 26 18 31 (by decide +kernel)
theorem n26b49 : No 26 49 131 := blockNo 26 49 82 (by decide +kernel)
theorem n26b131 : No 26 131 327 := blockNo 26 131 196 (by decide +kernel)
theorem n26b327 : No 26 327 726 := blockNo 26 327 399 (by decide +kernel)
theorem n26b726 : No 26 726 1127 := blockNo 26 726 401 (by decide +kernel)
theorem n26b1127 : No 26 1127 1260 := blockNo 26 1127 133 (by decide +kernel)
end Fmin
