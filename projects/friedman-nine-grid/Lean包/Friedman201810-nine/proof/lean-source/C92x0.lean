import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n92b0 : No 92 0 59 := blockNo 92 0 59 (by decide +kernel)
theorem n92b59 : No 92 59 357 := blockNo 92 59 298 (by decide +kernel)
end Fmin
