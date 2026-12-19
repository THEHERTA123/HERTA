import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n4b0 : No 4 0 37 := blockNo 4 0 37 (by decide +kernel)
theorem n4b37 : No 4 37 52 := blockNo 4 37 15 (by decide +kernel)
theorem n4b52 : No 4 52 64 := blockNo 4 52 12 (by decide +kernel)
theorem n4b64 : No 4 64 75 := blockNo 4 64 11 (by decide +kernel)
theorem n4b75 : No 4 75 88 := blockNo 4 75 13 (by decide +kernel)
theorem n4b88 : No 4 88 103 := blockNo 4 88 15 (by decide +kernel)
theorem n4b103 : No 4 103 121 := blockNo 4 103 18 (by decide +kernel)
theorem n4b121 : No 4 121 142 := blockNo 4 121 21 (by decide +kernel)
theorem n4b142 : No 4 142 166 := blockNo 4 142 24 (by decide +kernel)
theorem n4b166 : No 4 166 194 := blockNo 4 166 28 (by decide +kernel)
end Fmin
