import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n4b7498 : No 4 7498 7899 := blockNo 4 7498 401 (by decide +kernel)
theorem n4b7899 : No 4 7899 8190 := blockNo 4 7899 291 (by decide +kernel)
end Fmin
