import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n46b0 : No 46 0 22 := blockNo 46 0 22 (by decide +kernel)
theorem n46b22 : No 46 22 122 := blockNo 46 22 100 (by decide +kernel)
theorem n46b122 : No 46 122 504 := blockNo 46 122 382 (by decide +kernel)
theorem n46b504 : No 46 504 713 := blockNo 46 504 209 (by decide +kernel)
end Fmin
