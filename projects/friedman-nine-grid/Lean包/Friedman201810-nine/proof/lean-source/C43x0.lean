import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n43b0 : No 43 0 21 := blockNo 43 0 21 (by decide +kernel)
theorem n43b21 : No 43 21 105 := blockNo 43 21 84 (by decide +kernel)
theorem n43b105 : No 43 105 423 := blockNo 43 105 318 (by decide +kernel)
theorem n43b423 : No 43 423 762 := blockNo 43 423 339 (by decide +kernel)
end Fmin
