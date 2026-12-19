import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n3b8670 : No 3 8670 9071 := blockNo 3 8670 401 (by decide +kernel)
theorem n3b9071 : No 3 9071 9472 := blockNo 3 9071 401 (by decide +kernel)
theorem n3b9472 : No 3 9472 9873 := blockNo 3 9472 401 (by decide +kernel)
theorem n3b9873 : No 3 9873 10274 := blockNo 3 9873 401 (by decide +kernel)
theorem n3b10274 : No 3 10274 10675 := blockNo 3 10274 401 (by decide +kernel)
theorem n3b10675 : No 3 10675 10920 := blockNo 3 10675 245 (by decide +kernel)
end Fmin
