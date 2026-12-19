import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n12b1169 : No 12 1169 1570 := blockNo 12 1169 401 (by decide +kernel)
theorem n12b1570 : No 12 1570 1971 := blockNo 12 1570 401 (by decide +kernel)
theorem n12b1971 : No 12 1971 2372 := blockNo 12 1971 401 (by decide +kernel)
theorem n12b2372 : No 12 2372 2730 := blockNo 12 2372 358 (by decide +kernel)
end Fmin
