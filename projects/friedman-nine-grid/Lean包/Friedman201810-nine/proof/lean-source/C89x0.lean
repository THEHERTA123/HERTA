import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n89b0 : No 89 0 54 := blockNo 89 0 54 (by decide +kernel)
theorem n89b54 : No 89 54 369 := blockNo 89 54 315 (by decide +kernel)
end Fmin
