import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n145b0 : No 145 0 189 := blockNo 145 0 189 (by decide +kernel)
theorem n145b189 : No 145 189 226 := blockNo 145 189 37 (by decide +kernel)
end Fmin
