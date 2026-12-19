import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n56b0 : No 56 0 26 := blockNo 56 0 26 (by decide +kernel)
theorem n56b26 : No 56 26 192 := blockNo 56 26 166 (by decide +kernel)
theorem n56b192 : No 56 192 585 := blockNo 56 192 393 (by decide +kernel)
end Fmin
