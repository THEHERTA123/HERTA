import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n135b0 : No 135 0 153 := blockNo 135 0 153 (by decide +kernel)
theorem n135b153 : No 135 153 243 := blockNo 135 153 90 (by decide +kernel)
end Fmin
