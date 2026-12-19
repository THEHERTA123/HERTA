import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n18b0 : No 18 0 19 := blockNo 18 0 19 (by decide +kernel)
theorem n18b19 : No 18 19 39 := blockNo 18 19 20 (by decide +kernel)
theorem n18b39 : No 18 39 78 := blockNo 18 39 39 (by decide +kernel)
theorem n18b78 : No 18 78 155 := blockNo 18 78 77 (by decide +kernel)
theorem n18b155 : No 18 155 299 := blockNo 18 155 144 (by decide +kernel)
theorem n18b299 : No 18 299 551 := blockNo 18 299 252 (by decide +kernel)
theorem n18b551 : No 18 551 952 := blockNo 18 551 401 (by decide +kernel)
theorem n18b952 : No 18 952 1353 := blockNo 18 952 401 (by decide +kernel)
theorem n18b1353 : No 18 1353 1754 := blockNo 18 1353 401 (by decide +kernel)
theorem n18b1754 : No 18 1754 1820 := blockNo 18 1754 66 (by decide +kernel)
end Fmin
