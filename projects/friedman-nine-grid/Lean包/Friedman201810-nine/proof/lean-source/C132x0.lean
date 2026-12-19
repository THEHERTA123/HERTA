import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n132b0 : No 132 0 143 := blockNo 132 0 143 (by decide +kernel)
theorem n132b143 : No 132 143 249 := blockNo 132 143 106 (by decide +kernel)
end Fmin
