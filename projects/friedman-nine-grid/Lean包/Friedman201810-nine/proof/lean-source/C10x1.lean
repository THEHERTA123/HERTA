import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n10b747 : No 10 747 1040 := blockNo 10 747 293 (by decide +kernel)
theorem n10b1040 : No 10 1040 1420 := blockNo 10 1040 380 (by decide +kernel)
theorem n10b1420 : No 10 1420 1821 := blockNo 10 1420 401 (by decide +kernel)
theorem n10b1821 : No 10 1821 2222 := blockNo 10 1821 401 (by decide +kernel)
theorem n10b2222 : No 10 2222 2623 := blockNo 10 2222 401 (by decide +kernel)
theorem n10b2623 : No 10 2623 3024 := blockNo 10 2623 401 (by decide +kernel)
theorem n10b3024 : No 10 3024 3276 := blockNo 10 3024 252 (by decide +kernel)
end Fmin
