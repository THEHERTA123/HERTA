import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n71b0 : No 71 0 36 := blockNo 71 0 36 (by decide +kernel)
theorem n71b36 : No 71 36 357 := blockNo 71 36 321 (by decide +kernel)
theorem n71b357 : No 71 357 462 := blockNo 71 357 105 (by decide +kernel)
end Fmin
