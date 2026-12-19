import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n0b0 : No 0 0 1 := blockNo 0 0 1 (by decide +kernel)
end Fmin
