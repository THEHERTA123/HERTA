import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n1b231 : No 1 231 242 := blockNo 1 231 11 (by decide +kernel)
theorem n1b242 : No 1 242 253 := blockNo 1 242 11 (by decide +kernel)
theorem n1b253 : No 1 253 264 := blockNo 1 253 11 (by decide +kernel)
theorem n1b264 : No 1 264 275 := blockNo 1 264 11 (by decide +kernel)
theorem n1b275 : No 1 275 287 := blockNo 1 275 12 (by decide +kernel)
theorem n1b287 : No 1 287 299 := blockNo 1 287 12 (by decide +kernel)
theorem n1b299 : No 1 299 311 := blockNo 1 299 12 (by decide +kernel)
theorem n1b311 : No 1 311 324 := blockNo 1 311 13 (by decide +kernel)
theorem n1b324 : No 1 324 337 := blockNo 1 324 13 (by decide +kernel)
theorem n1b337 : No 1 337 351 := blockNo 1 337 14 (by decide +kernel)
end Fmin
