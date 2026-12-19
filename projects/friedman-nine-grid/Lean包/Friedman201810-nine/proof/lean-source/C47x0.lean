import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n47b0 : No 47 0 22 := blockNo 47 0 22 (by decide +kernel)
theorem n47b22 : No 47 22 125 := blockNo 47 22 103 (by decide +kernel)
theorem n47b125 : No 47 125 526 := blockNo 47 125 401 (by decide +kernel)
theorem n47b526 : No 47 526 698 := blockNo 47 526 172 (by decide +kernel)
end Fmin
