import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n66b0 : No 66 0 32 := blockNo 66 0 32 (by decide +kernel)
theorem n66b32 : No 66 32 292 := blockNo 66 32 260 (by decide +kernel)
theorem n66b292 : No 66 292 497 := blockNo 66 292 205 (by decide +kernel)
end Fmin
