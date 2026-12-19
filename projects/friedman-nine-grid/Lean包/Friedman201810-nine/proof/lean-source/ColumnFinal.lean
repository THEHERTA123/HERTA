import CheckSum
import TT15
import TT31
import TT47
import TT63
import TT79
import TT95
import TT111
import TT127
import TT143
import TT159
import TT175
import TT181
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Friedman201810
theorem psmall : ∀ t : Fin 182, pScan t.val = false := (Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 (Fin.cases t5 (Fin.cases t6 (Fin.cases t7 (Fin.cases t8 (Fin.cases t9 (Fin.cases t10 (Fin.cases t11 (Fin.cases t12 (Fin.cases t13 (Fin.cases t14 (Fin.cases t15 (Fin.cases t16 (Fin.cases t17 (Fin.cases t18 (Fin.cases t19 (Fin.cases t20 (Fin.cases t21 (Fin.cases t22 (Fin.cases t23 (Fin.cases t24 (Fin.cases t25 (Fin.cases t26 (Fin.cases t27 (Fin.cases t28 (Fin.cases t29 (Fin.cases t30 (Fin.cases t31 (Fin.cases t32 (Fin.cases t33 (Fin.cases t34 (Fin.cases t35 (Fin.cases t36 (Fin.cases t37 (Fin.cases t38 (Fin.cases t39 (Fin.cases t40 (Fin.cases t41 (Fin.cases t42 (Fin.cases t43 (Fin.cases t44 (Fin.cases t45 (Fin.cases t46 (Fin.cases t47 (Fin.cases t48 (Fin.cases t49 (Fin.cases t50 (Fin.cases t51 (Fin.cases t52 (Fin.cases t53 (Fin.cases t54 (Fin.cases t55 (Fin.cases t56 (Fin.cases t57 (Fin.cases t58 (Fin.cases t59 (Fin.cases t60 (Fin.cases t61 (Fin.cases t62 (Fin.cases t63 (Fin.cases t64 (Fin.cases t65 (Fin.cases t66 (Fin.cases t67 (Fin.cases t68 (Fin.cases t69 (Fin.cases t70 (Fin.cases t71 (Fin.cases t72 (Fin.cases t73 (Fin.cases t74 (Fin.cases t75 (Fin.cases t76 (Fin.cases t77 (Fin.cases t78 (Fin.cases t79 (Fin.cases t80 (Fin.cases t81 (Fin.cases t82 (Fin.cases t83 (Fin.cases t84 (Fin.cases t85 (Fin.cases t86 (Fin.cases t87 (Fin.cases t88 (Fin.cases t89 (Fin.cases t90 (Fin.cases t91 (Fin.cases t92 (Fin.cases t93 (Fin.cases t94 (Fin.cases t95 (Fin.cases t96 (Fin.cases t97 (Fin.cases t98 (Fin.cases t99 (Fin.cases t100 (Fin.cases t101 (Fin.cases t102 (Fin.cases t103 (Fin.cases t104 (Fin.cases t105 (Fin.cases t106 (Fin.cases t107 (Fin.cases t108 (Fin.cases t109 (Fin.cases t110 (Fin.cases t111 (Fin.cases t112 (Fin.cases t113 (Fin.cases t114 (Fin.cases t115 (Fin.cases t116 (Fin.cases t117 (Fin.cases t118 (Fin.cases t119 (Fin.cases t120 (Fin.cases t121 (Fin.cases t122 (Fin.cases t123 (Fin.cases t124 (Fin.cases t125 (Fin.cases t126 (Fin.cases t127 (Fin.cases t128 (Fin.cases t129 (Fin.cases t130 (Fin.cases t131 (Fin.cases t132 (Fin.cases t133 (Fin.cases t134 (Fin.cases t135 (Fin.cases t136 (Fin.cases t137 (Fin.cases t138 (Fin.cases t139 (Fin.cases t140 (Fin.cases t141 (Fin.cases t142 (Fin.cases t143 (Fin.cases t144 (Fin.cases t145 (Fin.cases t146 (Fin.cases t147 (Fin.cases t148 (Fin.cases t149 (Fin.cases t150 (Fin.cases t151 (Fin.cases t152 (Fin.cases t153 (Fin.cases t154 (Fin.cases t155 (Fin.cases t156 (Fin.cases t157 (Fin.cases t158 (Fin.cases t159 (Fin.cases t160 (Fin.cases t161 (Fin.cases t162 (Fin.cases t163 (Fin.cases t164 (Fin.cases t165 (Fin.cases t166 (Fin.cases t167 (Fin.cases t168 (Fin.cases t169 (Fin.cases t170 (Fin.cases t171 (Fin.cases t172 (Fin.cases t173 (Fin.cases t174 (Fin.cases t175 (Fin.cases t176 (Fin.cases t177 (Fin.cases t178 (Fin.cases t179 (Fin.cases t180 (Fin.cases t181 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem minProduct (M : Board) {S P : Nat} (q : SPP M S P) : 65520 ≤ P := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨t,ht⟩ := forcedP (faithfulParam M q) (minSum M q) (by omega)
  exact Bool.noConfusion (ht.symm.trans (psmall t))
theorem bothMinima : (∃ M : Board, SPP M 546 65520) ∧
    (∀ M : Board, ∀ S P : Nat, SPP M S P → 546 ≤ S ∧ 65520 ≤ P) :=
  ⟨optimumSum.1, fun M _ _ q => ⟨minSum M q, minProduct M q⟩⟩
#print axioms bothMinima
end Fmin
