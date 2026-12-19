import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n70b0 : No 70 0 35 := blockNo 70 0 35 (by decide +kernel)
theorem n70b35 : No 70 35 343 := blockNo 70 35 308 (by decide +kernel)
theorem n70b343 : No 70 343 468 := blockNo 70 343 125 (by decide +kernel)
end Fmin
