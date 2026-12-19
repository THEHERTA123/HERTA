import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n40b0 : No 40 0 20 := blockNo 40 0 20 (by decide +kernel)
theorem n40b20 : No 40 20 91 := blockNo 40 20 71 (by decide +kernel)
theorem n40b91 : No 40 91 351 := blockNo 40 91 260 (by decide +kernel)
theorem n40b351 : No 40 351 752 := blockNo 40 351 401 (by decide +kernel)
theorem n40b752 : No 40 752 819 := blockNo 40 752 67 (by decide +kernel)
end Fmin
