import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n2b0 : No 2 0 51 := blockNo 2 0 51 (by decide +kernel)
theorem n2b51 : No 2 51 73 := blockNo 2 51 22 (by decide +kernel)
theorem n2b73 : No 2 73 90 := blockNo 2 73 17 (by decide +kernel)
theorem n2b90 : No 2 90 104 := blockNo 2 90 14 (by decide +kernel)
theorem n2b104 : No 2 104 116 := blockNo 2 104 12 (by decide +kernel)
theorem n2b116 : No 2 116 127 := blockNo 2 116 11 (by decide +kernel)
theorem n2b127 : No 2 127 138 := blockNo 2 127 11 (by decide +kernel)
theorem n2b138 : No 2 138 150 := blockNo 2 138 12 (by decide +kernel)
theorem n2b150 : No 2 150 163 := blockNo 2 150 13 (by decide +kernel)
theorem n2b163 : No 2 163 177 := blockNo 2 163 14 (by decide +kernel)
end Fmin
