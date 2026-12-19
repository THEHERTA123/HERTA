import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n28b0 : No 28 0 18 := blockNo 28 0 18 (by decide +kernel)
theorem n28b18 : No 28 18 53 := blockNo 28 18 35 (by decide +kernel)
theorem n28b53 : No 28 53 151 := blockNo 28 53 98 (by decide +kernel)
theorem n28b151 : No 28 151 392 := blockNo 28 151 241 (by decide +kernel)
theorem n28b392 : No 28 392 793 := blockNo 28 392 401 (by decide +kernel)
theorem n28b793 : No 28 793 1170 := blockNo 28 793 377 (by decide +kernel)
end Fmin
