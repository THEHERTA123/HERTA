import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n58b0 : No 58 0 27 := blockNo 58 0 27 (by decide +kernel)
theorem n58b27 : No 58 27 209 := blockNo 58 27 182 (by decide +kernel)
theorem n58b209 : No 58 209 565 := blockNo 58 209 356 (by decide +kernel)
end Fmin
