import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n84b0 : No 84 0 49 := blockNo 84 0 49 (by decide +kernel)
theorem n84b49 : No 84 49 390 := blockNo 84 49 341 (by decide +kernel)
end Fmin
