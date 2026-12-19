import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n38b0 : No 38 0 19 := blockNo 38 0 19 (by decide +kernel)
theorem n38b19 : No 38 19 80 := blockNo 38 19 61 (by decide +kernel)
theorem n38b80 : No 38 80 298 := blockNo 38 80 218 (by decide +kernel)
theorem n38b298 : No 38 298 699 := blockNo 38 298 401 (by decide +kernel)
theorem n38b699 : No 38 699 863 := blockNo 38 699 164 (by decide +kernel)
end Fmin
