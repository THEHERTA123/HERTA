import MinCore
namespace Fmin
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pScan (t : Nat) := (List.range (65519/(2*t)+1)).any fun w =>
  t < w && (List.range ((min (t*w) (1+65519/(t*w)))+1)).any fun z =>
    2 < z && t*w%z == 0 && 546 ≤ z*w &&
      (List.range ((z+1)/2)).any fun u =>
        u>0 && t*u*(z-u)*w ≤ 65519 && bad (z*w) z u t
end Fmin
