import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n62b0 : No 62 0 29 := blockNo 62 0 29 (by decide +kernel)
theorem n62b29 : No 62 29 246 := blockNo 62 29 217 (by decide +kernel)
theorem n62b246 : No 62 246 529 := blockNo 62 246 283 (by decide +kernel)
end Fmin
