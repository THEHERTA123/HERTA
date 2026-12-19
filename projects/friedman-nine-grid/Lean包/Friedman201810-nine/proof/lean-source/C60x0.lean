import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n60b0 : No 60 0 28 := blockNo 60 0 28 (by decide +kernel)
theorem n60b28 : No 60 28 228 := blockNo 60 28 200 (by decide +kernel)
theorem n60b228 : No 60 228 546 := blockNo 60 228 318 (by decide +kernel)
end Fmin
