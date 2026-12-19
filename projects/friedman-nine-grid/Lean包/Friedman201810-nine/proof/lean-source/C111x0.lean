import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n111b0 : No 111 0 94 := blockNo 111 0 94 (by decide +kernel)
theorem n111b94 : No 111 94 296 := blockNo 111 94 202 (by decide +kernel)
end Fmin
