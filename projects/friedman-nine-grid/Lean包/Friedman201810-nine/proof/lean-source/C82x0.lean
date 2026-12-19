import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n82b0 : No 82 0 46 := blockNo 82 0 46 (by decide +kernel)
theorem n82b46 : No 82 46 400 := blockNo 82 46 354 (by decide +kernel)
end Fmin
