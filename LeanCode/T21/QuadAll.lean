import T21.DomT
import T21.Quadc0NN
import T21.Quadc1LL
import T21.Quadc1rNa
import T21.Quadc1rNb
import T21.Quadc1rSa1
import T21.Quadc1rSa2
import T21.Quadc1rSb
import T21.Quadc1rra
import T21.Quadc1rrb
import T21.Quadc1rrc
import T21.Quadc1rrd
import T21.Quadc1rre
import T21.QuadcNLL
import T21.QuadcNrN
import T21.QuadcNrS
import T21.QuadNrr
import T21.QuadcR2P0X
import T21.QuadcR2H0SaSrB
import T21.QuadcR2H2SbSrB
import T21.QuadcR2H2fourrB

/-! # The four-point part: a minimizer in one of the twenty boxes of the cover is in one of the ten start balls -/
set_option maxRecDepth 100000
namespace T21.Quad

/-- **Four-point part**, the hypothesis `quad` of `Glue.ends`. -/
theorem quad : ∀ B ∈ Dom.all, ∀ Y, minimizes Y → InBox B Y → ∃ t, (Glue.T t).Has Y :=
  AllP.out (p := fun B => ∀ Y, minimizes Y → InBox B Y → ∃ t, (Glue.T t).Has Y)
    (.cons c0NN.box (.cons c1LL.box (.cons c1rNa.box (.cons c1rNb.box (.cons c1rSa1.box (.cons c1rSa2.box (.cons c1rSb.box (.cons c1rra.box (.cons c1rrb.box (.cons c1rrc.box
    (.cons c1rrd.box (.cons c1rre.box (.cons cNLL.box (.cons cNrN.box (.cons cNrS.box (.cons Nrr.box (.cons cR2P0X.box (.cons cR2H0SaSrB.box (.cons cR2H2SbSrB.box
    (.cons cR2H2fourrB.box .nil))))))))))))))))))))
end T21.Quad
#print axioms T21.Quad.quad
