import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n14b0 : No 14 0 20 := blockNo 14 0 20 (by decide +kernel)
theorem n14b20 : No 14 20 35 := blockNo 14 20 15 (by decide +kernel)
theorem n14b35 : No 14 35 61 := blockNo 14 35 26 (by decide +kernel)
theorem n14b61 : No 14 61 105 := blockNo 14 61 44 (by decide +kernel)
theorem n14b105 : No 14 105 179 := blockNo 14 105 74 (by decide +kernel)
theorem n14b179 : No 14 179 300 := blockNo 14 179 121 (by decide +kernel)
theorem n14b300 : No 14 300 492 := blockNo 14 300 192 (by decide +kernel)
theorem n14b492 : No 14 492 780 := blockNo 14 492 288 (by decide +kernel)
theorem n14b780 : No 14 780 1181 := blockNo 14 780 401 (by decide +kernel)
theorem n14b1181 : No 14 1181 1582 := blockNo 14 1181 401 (by decide +kernel)
end Fmin
