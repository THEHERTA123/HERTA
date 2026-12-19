import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n68b0 : No 68 0 33 := blockNo 68 0 33 (by decide +kernel)
theorem n68b33 : No 68 33 312 := blockNo 68 33 279 (by decide +kernel)
theorem n68b312 : No 68 312 482 := blockNo 68 312 170 (by decide +kernel)
end Fmin
