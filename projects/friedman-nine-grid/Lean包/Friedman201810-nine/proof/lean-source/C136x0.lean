import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n136b0 : No 136 0 156 := blockNo 136 0 156 (by decide +kernel)
theorem n136b156 : No 136 156 241 := blockNo 136 156 85 (by decide +kernel)
end Fmin
