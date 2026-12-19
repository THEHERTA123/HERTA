import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n50b0 : No 50 0 23 := blockNo 50 0 23 (by decide +kernel)
theorem n50b23 : No 50 23 144 := blockNo 50 23 121 (by decide +kernel)
theorem n50b144 : No 50 144 545 := blockNo 50 144 401 (by decide +kernel)
theorem n50b545 : No 50 545 656 := blockNo 50 545 111 (by decide +kernel)
end Fmin
