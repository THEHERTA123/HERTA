import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n139b0 : No 139 0 167 := blockNo 139 0 167 (by decide +kernel)
theorem n139b167 : No 139 167 236 := blockNo 139 167 69 (by decide +kernel)
end Fmin
