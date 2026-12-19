import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n25b0 : No 25 0 18 := blockNo 25 0 18 (by decide +kernel)
theorem n25b18 : No 25 18 47 := blockNo 25 18 29 (by decide +kernel)
theorem n25b47 : No 25 47 121 := blockNo 25 47 74 (by decide +kernel)
theorem n25b121 : No 25 121 295 := blockNo 25 121 174 (by decide +kernel)
theorem n25b295 : No 25 295 648 := blockNo 25 295 353 (by decide +kernel)
theorem n25b648 : No 25 648 1049 := blockNo 25 648 401 (by decide +kernel)
theorem n25b1049 : No 25 1049 1311 := blockNo 25 1049 262 (by decide +kernel)
end Fmin
