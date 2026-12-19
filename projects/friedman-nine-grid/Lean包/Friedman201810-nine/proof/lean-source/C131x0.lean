import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n131b0 : No 131 0 140 := blockNo 131 0 140 (by decide +kernel)
theorem n131b140 : No 131 140 251 := blockNo 131 140 111 (by decide +kernel)
end Fmin
