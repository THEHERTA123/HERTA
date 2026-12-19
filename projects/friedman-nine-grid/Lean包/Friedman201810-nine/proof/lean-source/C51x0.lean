import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n51b0 : No 51 0 23 := blockNo 51 0 23 (by decide +kernel)
theorem n51b23 : No 51 23 148 := blockNo 51 23 125 (by decide +kernel)
theorem n51b148 : No 51 148 549 := blockNo 51 148 401 (by decide +kernel)
theorem n51b549 : No 51 549 643 := blockNo 51 549 94 (by decide +kernel)
end Fmin
