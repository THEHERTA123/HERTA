import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n109b0 : No 109 0 89 := blockNo 109 0 89 (by decide +kernel)
theorem n109b89 : No 109 89 301 := blockNo 109 89 212 (by decide +kernel)
end Fmin
