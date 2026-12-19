import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n24b0 : No 24 0 18 := blockNo 24 0 18 (by decide +kernel)
theorem n24b18 : No 24 18 46 := blockNo 24 18 28 (by decide +kernel)
theorem n24b46 : No 24 46 115 := blockNo 24 46 69 (by decide +kernel)
theorem n24b115 : No 24 115 273 := blockNo 24 115 158 (by decide +kernel)
theorem n24b273 : No 24 273 595 := blockNo 24 273 322 (by decide +kernel)
theorem n24b595 : No 24 595 996 := blockNo 24 595 401 (by decide +kernel)
theorem n24b996 : No 24 996 1365 := blockNo 24 996 369 (by decide +kernel)
end Fmin
