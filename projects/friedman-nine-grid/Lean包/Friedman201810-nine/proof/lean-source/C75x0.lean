import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n75b0 : No 75 0 40 := blockNo 75 0 40 (by decide +kernel)
theorem n75b40 : No 75 40 409 := blockNo 75 40 369 (by decide +kernel)
theorem n75b409 : No 75 409 437 := blockNo 75 409 28 (by decide +kernel)
end Fmin
