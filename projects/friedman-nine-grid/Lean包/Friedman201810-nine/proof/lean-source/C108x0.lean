import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n108b0 : No 108 0 88 := blockNo 108 0 88 (by decide +kernel)
theorem n108b88 : No 108 88 304 := blockNo 108 88 216 (by decide +kernel)
end Fmin
