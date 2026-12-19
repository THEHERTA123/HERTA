import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n107b0 : No 107 0 85 := blockNo 107 0 85 (by decide +kernel)
theorem n107b85 : No 107 85 307 := blockNo 107 85 222 (by decide +kernel)
end Fmin
