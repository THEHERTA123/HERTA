import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n35b0 : No 35 0 19 := blockNo 35 0 19 (by decide +kernel)
theorem n35b19 : No 35 19 72 := blockNo 35 19 53 (by decide +kernel)
theorem n35b72 : No 35 72 250 := blockNo 35 72 178 (by decide +kernel)
theorem n35b250 : No 35 250 651 := blockNo 35 250 401 (by decide +kernel)
theorem n35b651 : No 35 651 936 := blockNo 35 651 285 (by decide +kernel)
end Fmin
