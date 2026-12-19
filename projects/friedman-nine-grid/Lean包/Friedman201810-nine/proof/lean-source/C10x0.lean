import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n10b0 : No 10 0 24 := blockNo 10 0 24 (by decide +kernel)
theorem n10b24 : No 10 24 36 := blockNo 10 24 12 (by decide +kernel)
theorem n10b36 : No 10 36 54 := blockNo 10 36 18 (by decide +kernel)
theorem n10b54 : No 10 54 80 := blockNo 10 54 26 (by decide +kernel)
theorem n10b80 : No 10 80 118 := blockNo 10 80 38 (by decide +kernel)
theorem n10b118 : No 10 118 174 := blockNo 10 118 56 (by decide +kernel)
theorem n10b174 : No 10 174 254 := blockNo 10 174 80 (by decide +kernel)
theorem n10b254 : No 10 254 368 := blockNo 10 254 114 (by decide +kernel)
theorem n10b368 : No 10 368 528 := blockNo 10 368 160 (by decide +kernel)
theorem n10b528 : No 10 528 747 := blockNo 10 528 219 (by decide +kernel)
end Fmin
