import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n55b0 : No 55 0 25 := blockNo 55 0 25 (by decide +kernel)
theorem n55b25 : No 55 25 179 := blockNo 55 25 154 (by decide +kernel)
theorem n55b179 : No 55 179 580 := blockNo 55 179 401 (by decide +kernel)
theorem n55b580 : No 55 580 596 := blockNo 55 580 16 (by decide +kernel)
end Fmin
