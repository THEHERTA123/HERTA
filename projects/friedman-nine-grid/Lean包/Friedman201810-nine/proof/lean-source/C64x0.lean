import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n64b0 : No 64 0 30 := blockNo 64 0 30 (by decide +kernel)
theorem n64b30 : No 64 30 266 := blockNo 64 30 236 (by decide +kernel)
theorem n64b266 : No 64 266 512 := blockNo 64 266 246 (by decide +kernel)
end Fmin
