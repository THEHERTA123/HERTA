import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n146b0 : No 146 0 193 := blockNo 146 0 193 (by decide +kernel)
theorem n146b193 : No 146 193 225 := blockNo 146 193 32 (by decide +kernel)
end Fmin
