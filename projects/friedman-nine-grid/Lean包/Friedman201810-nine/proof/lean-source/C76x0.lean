import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n76b0 : No 76 0 41 := blockNo 76 0 41 (by decide +kernel)
theorem n76b41 : No 76 41 421 := blockNo 76 41 380 (by decide +kernel)
theorem n76b421 : No 76 421 432 := blockNo 76 421 11 (by decide +kernel)
end Fmin
