import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n34b0 : No 34 0 18 := blockNo 34 0 18 (by decide +kernel)
theorem n34b18 : No 34 18 66 := blockNo 34 18 48 (by decide +kernel)
theorem n34b66 : No 34 66 224 := blockNo 34 66 158 (by decide +kernel)
theorem n34b224 : No 34 224 625 := blockNo 34 224 401 (by decide +kernel)
theorem n34b625 : No 34 625 964 := blockNo 34 625 339 (by decide +kernel)
end Fmin
