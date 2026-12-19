import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n39b0 : No 39 0 20 := blockNo 39 0 20 (by decide +kernel)
theorem n39b20 : No 39 20 88 := blockNo 39 20 68 (by decide +kernel)
theorem n39b88 : No 39 88 332 := blockNo 39 88 244 (by decide +kernel)
theorem n39b332 : No 39 332 733 := blockNo 39 332 401 (by decide +kernel)
theorem n39b733 : No 39 733 840 := blockNo 39 733 107 (by decide +kernel)
end Fmin
