import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n32b0 : No 32 0 18 := blockNo 32 0 18 (by decide +kernel)
theorem n32b18 : No 32 18 61 := blockNo 32 18 43 (by decide +kernel)
theorem n32b61 : No 32 61 196 := blockNo 32 61 135 (by decide +kernel)
theorem n32b196 : No 32 196 542 := blockNo 32 196 346 (by decide +kernel)
theorem n32b542 : No 32 542 943 := blockNo 32 542 401 (by decide +kernel)
theorem n32b943 : No 32 943 1024 := blockNo 32 943 81 (by decide +kernel)
end Fmin
