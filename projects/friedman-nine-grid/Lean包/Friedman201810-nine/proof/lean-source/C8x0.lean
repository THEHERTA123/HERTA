import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n8b0 : No 8 0 26 := blockNo 8 0 26 (by decide +kernel)
theorem n8b26 : No 8 26 38 := blockNo 8 26 12 (by decide +kernel)
theorem n8b38 : No 8 38 52 := blockNo 8 38 14 (by decide +kernel)
theorem n8b52 : No 8 52 72 := blockNo 8 52 20 (by decide +kernel)
theorem n8b72 : No 8 72 99 := blockNo 8 72 27 (by decide +kernel)
theorem n8b99 : No 8 99 135 := blockNo 8 99 36 (by decide +kernel)
theorem n8b135 : No 8 135 184 := blockNo 8 135 49 (by decide +kernel)
theorem n8b184 : No 8 184 250 := blockNo 8 184 66 (by decide +kernel)
theorem n8b250 : No 8 250 338 := blockNo 8 250 88 (by decide +kernel)
theorem n8b338 : No 8 338 455 := blockNo 8 338 117 (by decide +kernel)
end Fmin
