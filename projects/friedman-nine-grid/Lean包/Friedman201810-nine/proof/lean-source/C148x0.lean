import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n148b0 : No 148 0 198 := blockNo 148 0 198 (by decide +kernel)
theorem n148b198 : No 148 198 222 := blockNo 148 198 24 (by decide +kernel)
end Fmin
