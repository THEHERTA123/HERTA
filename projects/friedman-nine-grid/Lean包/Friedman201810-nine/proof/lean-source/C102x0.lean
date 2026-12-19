import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n102b0 : No 102 0 76 := blockNo 102 0 76 (by decide +kernel)
theorem n102b76 : No 102 76 322 := blockNo 102 76 246 (by decide +kernel)
end Fmin
