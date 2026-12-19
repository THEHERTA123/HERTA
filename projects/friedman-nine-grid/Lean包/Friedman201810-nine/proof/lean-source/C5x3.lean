import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n5b5210 : No 5 5210 5611 := blockNo 5 5210 401 (by decide +kernel)
theorem n5b5611 : No 5 5611 6012 := blockNo 5 5611 401 (by decide +kernel)
theorem n5b6012 : No 5 6012 6413 := blockNo 5 6012 401 (by decide +kernel)
theorem n5b6413 : No 5 6413 6552 := blockNo 5 6413 139 (by decide +kernel)
end Fmin
