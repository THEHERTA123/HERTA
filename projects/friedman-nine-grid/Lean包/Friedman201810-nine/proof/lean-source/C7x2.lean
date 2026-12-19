import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n7b3147 : No 7 3147 3548 := blockNo 7 3147 401 (by decide +kernel)
theorem n7b3548 : No 7 3548 3949 := blockNo 7 3548 401 (by decide +kernel)
theorem n7b3949 : No 7 3949 4350 := blockNo 7 3949 401 (by decide +kernel)
theorem n7b4350 : No 7 4350 4680 := blockNo 7 4350 330 (by decide +kernel)
end Fmin
