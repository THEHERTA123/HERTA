import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n49b0 : No 49 0 23 := blockNo 49 0 23 (by decide +kernel)
theorem n49b23 : No 49 23 139 := blockNo 49 23 116 (by decide +kernel)
theorem n49b139 : No 49 139 540 := blockNo 49 139 401 (by decide +kernel)
theorem n49b540 : No 49 540 669 := blockNo 49 540 129 (by decide +kernel)
end Fmin
