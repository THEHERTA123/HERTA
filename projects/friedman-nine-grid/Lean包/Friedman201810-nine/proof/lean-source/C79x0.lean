import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n79b0 : No 79 0 43 := blockNo 79 0 43 (by decide +kernel)
theorem n79b43 : No 79 43 415 := blockNo 79 43 372 (by decide +kernel)
end Fmin
