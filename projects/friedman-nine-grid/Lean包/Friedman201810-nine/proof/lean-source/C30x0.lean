import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n30b0 : No 30 0 18 := blockNo 30 0 18 (by decide +kernel)
theorem n30b18 : No 30 18 57 := blockNo 30 18 39 (by decide +kernel)
theorem n30b57 : No 30 57 173 := blockNo 30 57 116 (by decide +kernel)
theorem n30b173 : No 30 173 466 := blockNo 30 173 293 (by decide +kernel)
theorem n30b466 : No 30 466 867 := blockNo 30 466 401 (by decide +kernel)
theorem n30b867 : No 30 867 1092 := blockNo 30 867 225 (by decide +kernel)
end Fmin
