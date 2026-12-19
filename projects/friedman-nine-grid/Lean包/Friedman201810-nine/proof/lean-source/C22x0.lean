import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n22b0 : No 22 0 18 := blockNo 22 0 18 (by decide +kernel)
theorem n22b18 : No 22 18 42 := blockNo 22 18 24 (by decide +kernel)
theorem n22b42 : No 22 42 98 := blockNo 22 42 56 (by decide +kernel)
theorem n22b98 : No 22 98 220 := blockNo 22 98 122 (by decide +kernel)
theorem n22b220 : No 22 220 466 := blockNo 22 220 246 (by decide +kernel)
theorem n22b466 : No 22 466 867 := blockNo 22 466 401 (by decide +kernel)
theorem n22b867 : No 22 867 1268 := blockNo 22 867 401 (by decide +kernel)
theorem n22b1268 : No 22 1268 1490 := blockNo 22 1268 222 (by decide +kernel)
end Fmin
