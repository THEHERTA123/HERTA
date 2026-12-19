import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n94b0 : No 94 0 62 := blockNo 94 0 62 (by decide +kernel)
theorem n94b62 : No 94 62 349 := blockNo 94 62 287 (by decide +kernel)
end Fmin
