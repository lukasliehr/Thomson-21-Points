import T21.CellTargetSound
import T21.CellStopsK
namespace T21.Ref.Cell.Target
open Glue CAP
noncomputable section
def Done (t : Fin 10) (p : PN) (Y : Config) : Prop :=
  Congruent Y (conf p) ∨ ∃ s : Fin 10, s<t ∧ Phys (Glue.T s).X (startR s) Y
theorem rowB {C q c cap : ℕ} {Y : Config} (g : rowK C q c cap = true) (b : InB C q Y) : InB c cap Y := by
  have e : C=c := of_decide_eq_true (bt g).1
  have l : q≤cap := of_decide_eq_true (bt g).2
  subst c
  exact b.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr l) (by positivity))
theorem useTable {t s : Fin 10} {z : Cert} {X q c cap : ℕ} {p : PN} {Y : Config}
    (lt : s<t) (hi : imageK z (tx s) c = true) (hr : radiusK z cap (startNum s) = true)
    (b : InB X q Y) (g : rowK X q c cap = true) : Done t p Y :=
  Or.inr ⟨s,lt,target_sound hi hr (rowB g b)⟩
theorem useEnd {t : Fin 10} {z : Cert} {X q c cap : ℕ} {p : PN} {Y : Config}
    (hi : imageK z Ref.Lift.End.xt c = true) (hr : radiusK z cap 4000 = true)
    (b : InB X q Y) (cr : Critical p) (hm : minimizes Y) (g : rowK X q c cap = true) : Done t p Y :=
  Or.inl (end_sound cr hm hi hr (rowB g b))
theorem either {a b : Bool} {P : Prop} (f : a=true → P) (g : b=true → P) (h : (a || b)=true) : P :=
  (Bool.or_eq_true_iff.mp h).elim f g
end
end T21.Ref.Cell.Target
