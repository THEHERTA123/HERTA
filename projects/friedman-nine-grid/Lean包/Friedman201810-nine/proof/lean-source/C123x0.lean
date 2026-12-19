import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n123b0 : No 123 0 119 := blockNo 123 0 119 (by decide +kernel)
theorem n123b119 : No 123 119 267 := blockNo 123 119 148 (by decide +kernel)
end Fmin
