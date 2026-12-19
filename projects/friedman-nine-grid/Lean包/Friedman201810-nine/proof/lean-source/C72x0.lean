import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n72b0 : No 72 0 37 := blockNo 72 0 37 (by decide +kernel)
theorem n72b37 : No 72 37 371 := blockNo 72 37 334 (by decide +kernel)
theorem n72b371 : No 72 371 455 := blockNo 72 371 84 (by decide +kernel)
end Fmin
