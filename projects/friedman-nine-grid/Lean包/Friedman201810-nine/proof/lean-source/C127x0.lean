import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n127b0 : No 127 0 129 := blockNo 127 0 129 (by decide +kernel)
theorem n127b129 : No 127 129 258 := blockNo 127 129 129 (by decide +kernel)
end Fmin
