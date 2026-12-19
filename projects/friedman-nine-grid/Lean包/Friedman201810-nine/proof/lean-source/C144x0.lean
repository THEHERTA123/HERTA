import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n144b0 : No 144 0 187 := blockNo 144 0 187 (by decide +kernel)
theorem n144b187 : No 144 187 228 := blockNo 144 187 41 (by decide +kernel)
end Fmin
