import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n140b0 : No 140 0 173 := blockNo 140 0 173 (by decide +kernel)
theorem n140b173 : No 140 173 234 := blockNo 140 173 61 (by decide +kernel)
end Fmin
