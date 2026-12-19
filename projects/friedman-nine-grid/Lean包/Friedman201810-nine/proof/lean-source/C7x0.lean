import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n7b0 : No 7 0 28 := blockNo 7 0 28 (by decide +kernel)
theorem n7b28 : No 7 28 40 := blockNo 7 28 12 (by decide +kernel)
theorem n7b40 : No 7 40 53 := blockNo 7 40 13 (by decide +kernel)
theorem n7b53 : No 7 53 70 := blockNo 7 53 17 (by decide +kernel)
theorem n7b70 : No 7 70 92 := blockNo 7 70 22 (by decide +kernel)
theorem n7b92 : No 7 92 121 := blockNo 7 92 29 (by decide +kernel)
theorem n7b121 : No 7 121 159 := blockNo 7 121 38 (by decide +kernel)
theorem n7b159 : No 7 159 209 := blockNo 7 159 50 (by decide +kernel)
theorem n7b209 : No 7 209 274 := blockNo 7 209 65 (by decide +kernel)
theorem n7b274 : No 7 274 357 := blockNo 7 274 83 (by decide +kernel)
end Fmin
