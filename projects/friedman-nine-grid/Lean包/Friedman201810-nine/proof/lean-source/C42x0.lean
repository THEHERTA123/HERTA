import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n42b0 : No 42 0 20 := blockNo 42 0 20 (by decide +kernel)
theorem n42b20 : No 42 20 97 := blockNo 42 20 77 (by decide +kernel)
theorem n42b97 : No 42 97 387 := blockNo 42 97 290 (by decide +kernel)
theorem n42b387 : No 42 387 780 := blockNo 42 387 393 (by decide +kernel)
end Fmin
