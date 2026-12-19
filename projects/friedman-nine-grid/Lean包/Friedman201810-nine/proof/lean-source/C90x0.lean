import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n90b0 : No 90 0 56 := blockNo 90 0 56 (by decide +kernel)
theorem n90b56 : No 90 56 364 := blockNo 90 56 308 (by decide +kernel)
end Fmin
