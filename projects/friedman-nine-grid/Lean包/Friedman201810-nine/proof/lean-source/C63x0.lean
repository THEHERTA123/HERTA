import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n63b0 : No 63 0 30 := blockNo 63 0 30 (by decide +kernel)
theorem n63b30 : No 63 30 259 := blockNo 63 30 229 (by decide +kernel)
theorem n63b259 : No 63 259 520 := blockNo 63 259 261 (by decide +kernel)
end Fmin
