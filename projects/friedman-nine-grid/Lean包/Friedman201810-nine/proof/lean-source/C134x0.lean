import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n134b0 : No 134 0 151 := blockNo 134 0 151 (by decide +kernel)
theorem n134b151 : No 134 151 245 := blockNo 134 151 94 (by decide +kernel)
end Fmin
