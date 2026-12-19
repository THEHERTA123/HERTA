import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n13b0 : No 13 0 21 := blockNo 13 0 21 (by decide +kernel)
theorem n13b21 : No 13 21 35 := blockNo 13 21 14 (by decide +kernel)
theorem n13b35 : No 13 35 58 := blockNo 13 35 23 (by decide +kernel)
theorem n13b58 : No 13 58 96 := blockNo 13 58 38 (by decide +kernel)
theorem n13b96 : No 13 96 158 := blockNo 13 96 62 (by decide +kernel)
theorem n13b158 : No 13 158 257 := blockNo 13 158 99 (by decide +kernel)
theorem n13b257 : No 13 257 412 := blockNo 13 257 155 (by decide +kernel)
theorem n13b412 : No 13 412 644 := blockNo 13 412 232 (by decide +kernel)
theorem n13b644 : No 13 644 977 := blockNo 13 644 333 (by decide +kernel)
theorem n13b977 : No 13 977 1378 := blockNo 13 977 401 (by decide +kernel)
end Fmin
