import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n73b0 : No 73 0 38 := blockNo 73 0 38 (by decide +kernel)
theorem n73b38 : No 73 38 384 := blockNo 73 38 346 (by decide +kernel)
theorem n73b384 : No 73 384 449 := blockNo 73 384 65 (by decide +kernel)
end Fmin
