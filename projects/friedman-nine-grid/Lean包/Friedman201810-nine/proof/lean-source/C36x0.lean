import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n36b0 : No 36 0 19 := blockNo 36 0 19 (by decide +kernel)
theorem n36b19 : No 36 19 75 := blockNo 36 19 56 (by decide +kernel)
theorem n36b75 : No 36 75 267 := blockNo 36 75 192 (by decide +kernel)
theorem n36b267 : No 36 267 668 := blockNo 36 267 401 (by decide +kernel)
theorem n36b668 : No 36 668 910 := blockNo 36 668 242 (by decide +kernel)
end Fmin
