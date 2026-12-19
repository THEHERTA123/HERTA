import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n61b0 : No 61 0 29 := blockNo 61 0 29 (by decide +kernel)
theorem n61b29 : No 61 29 240 := blockNo 61 29 211 (by decide +kernel)
theorem n61b240 : No 61 240 538 := blockNo 61 240 298 (by decide +kernel)
end Fmin
