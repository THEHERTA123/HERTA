import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n19b0 : No 19 0 18 := blockNo 19 0 18 (by decide +kernel)
theorem n19b18 : No 19 18 38 := blockNo 19 18 20 (by decide +kernel)
theorem n19b38 : No 19 38 79 := blockNo 19 38 41 (by decide +kernel)
theorem n19b79 : No 19 79 162 := blockNo 19 79 83 (by decide +kernel)
theorem n19b162 : No 19 162 321 := blockNo 19 162 159 (by decide +kernel)
theorem n19b321 : No 19 321 604 := blockNo 19 321 283 (by decide +kernel)
theorem n19b604 : No 19 604 1005 := blockNo 19 604 401 (by decide +kernel)
theorem n19b1005 : No 19 1005 1406 := blockNo 19 1005 401 (by decide +kernel)
theorem n19b1406 : No 19 1406 1725 := blockNo 19 1406 319 (by decide +kernel)
end Fmin
