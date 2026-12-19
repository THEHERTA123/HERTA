import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n41b0 : No 41 0 20 := blockNo 41 0 20 (by decide +kernel)
theorem n41b20 : No 41 20 94 := blockNo 41 20 74 (by decide +kernel)
theorem n41b94 : No 41 94 369 := blockNo 41 94 275 (by decide +kernel)
theorem n41b369 : No 41 369 770 := blockNo 41 369 401 (by decide +kernel)
theorem n41b770 : No 41 770 800 := blockNo 41 770 30 (by decide +kernel)
end Fmin
