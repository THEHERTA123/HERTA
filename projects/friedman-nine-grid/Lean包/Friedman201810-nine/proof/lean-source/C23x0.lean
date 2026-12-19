import BlockLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem n23b0 : No 23 0 18 := blockNo 23 0 18 (by decide +kernel)
theorem n23b18 : No 23 18 44 := blockNo 23 18 26 (by decide +kernel)
theorem n23b44 : No 23 44 106 := blockNo 23 44 62 (by decide +kernel)
theorem n23b106 : No 23 106 245 := blockNo 23 106 139 (by decide +kernel)
theorem n23b245 : No 23 245 527 := blockNo 23 245 282 (by decide +kernel)
theorem n23b527 : No 23 527 928 := blockNo 23 527 401 (by decide +kernel)
theorem n23b928 : No 23 928 1329 := blockNo 23 928 401 (by decide +kernel)
theorem n23b1329 : No 23 1329 1425 := blockNo 23 1329 96 (by decide +kernel)
end Fmin
