import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n99b0 : No 99 0 71 := blockNo 99 0 71 (by decide +kernel)
theorem n99b71 : No 99 71 331 := blockNo 99 71 260 (by decide +kernel)
end Fmin
