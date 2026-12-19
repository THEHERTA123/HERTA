import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n44b0 : No 44 0 21 := blockNo 44 0 21 (by decide +kernel)
theorem n44b21 : No 44 21 108 := blockNo 44 21 87 (by decide +kernel)
theorem n44b108 : No 44 108 442 := blockNo 44 108 334 (by decide +kernel)
theorem n44b442 : No 44 442 745 := blockNo 44 442 303 (by decide +kernel)
end Fmin
