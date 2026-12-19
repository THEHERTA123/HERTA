import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n45b0 : No 45 0 21 := blockNo 45 0 21 (by decide +kernel)
theorem n45b21 : No 45 21 112 := blockNo 45 21 91 (by decide +kernel)
theorem n45b112 : No 45 112 464 := blockNo 45 112 352 (by decide +kernel)
theorem n45b464 : No 45 464 728 := blockNo 45 464 264 (by decide +kernel)
end Fmin
