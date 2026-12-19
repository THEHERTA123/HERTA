import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n65b0 : No 65 0 31 := blockNo 65 0 31 (by decide +kernel)
theorem n65b31 : No 65 31 281 := blockNo 65 31 250 (by decide +kernel)
theorem n65b281 : No 65 281 504 := blockNo 65 281 223 (by decide +kernel)
end Fmin
