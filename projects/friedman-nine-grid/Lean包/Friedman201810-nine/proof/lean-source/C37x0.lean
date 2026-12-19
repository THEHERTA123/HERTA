import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n37b0 : No 37 0 19 := blockNo 37 0 19 (by decide +kernel)
theorem n37b19 : No 37 19 77 := blockNo 37 19 58 (by decide +kernel)
theorem n37b77 : No 37 77 281 := blockNo 37 77 204 (by decide +kernel)
theorem n37b281 : No 37 281 682 := blockNo 37 281 401 (by decide +kernel)
theorem n37b682 : No 37 682 886 := blockNo 37 682 204 (by decide +kernel)
end Fmin
