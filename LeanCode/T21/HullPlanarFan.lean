import T21.HullFacetSets
import Mathlib.Analysis.Convex.Combination
namespace T21.PlanarFan
open Finset Set
noncomputable section
abbrev Plane := ℝ × ℝ

def quad (a b c t : ℝ) := a+b*t+c*t^2
def rim (a b c t : ℝ) : Plane := ((quad a b c t)⁻¹,t*(quad a b c t)⁻¹)
def chord (a b c l r : ℝ) (p : Plane) := (a-c*l*r)*p.1+(b+c*(l+r))*p.2
def cell (a b c l r : ℝ) : Set Plane := convexHull ℝ {0,rim a b c l,rim a b c r}

theorem chord_at (a b c l r t : ℝ) (hp : 0 < quad a b c t) (hc : 0 ≤ c) (side : t ≤ l ∨ r ≤ t) (lr : l ≤ r) :
    chord a b c l r (rim a b c t) ≤ 1 := by
  have z : 0 ≤ c*((t-l)*(t-r)) := by
    apply mul_nonneg hc
    rcases side with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans lr))
    · exact mul_nonneg (sub_nonneg.mpr (lr.trans h)) (sub_nonneg.mpr h)
  have v : (a-c*l*r)+(b+c*(l+r))*t ≤ quad a b c t := by unfold quad; linarith only [z]
  have m := mul_le_mul_of_nonneg_right v (inv_nonneg.mpr hp.le)
  rw [mul_inv_cancel₀ hp.ne'] at m
  unfold chord rim
  dsimp only
  linarith only [m]

theorem convex_linear (a b d : ℝ) : Convex ℝ {p : Plane | a*p.1+b*p.2 ≤ d} := by
  intro x hx y hy t u ht hu weights
  change a*(t*x.1+u*y.1)+b*(t*x.2+u*y.2) ≤ d
  change a*x.1+b*x.2≤d at hx
  change a*y.1+b*y.2≤d at hy
  have v := add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy hu)
  calc
    _ = t*(a*x.1+b*x.2)+u*(a*y.1+b*y.2) := by ring
    _ ≤ t*d+u*d := v
    _ = d := by rw [←add_mul,weights,one_mul]

theorem convex_chord (a b c l r : ℝ) : Convex ℝ {p : Plane | chord a b c l r p ≤ 1} :=
  convex_linear _ _ _

theorem cell_mem {a b c l r : ℝ} (lt : l<r) (ql : 0 < quad a b c l) (qr : 0 < quad a b c r) (p : Plane)
    (lo : l*p.1 ≤ p.2) (hi : p.2 ≤ r*p.1) (limit : chord a b c l r p ≤ 1) : p∈cell a b c l r := by
  let L := (r*p.1-p.2)/(r-l)
  let R := (p.2-l*p.1)/(r-l)
  have den := sub_pos.mpr lt
  have l0 : 0≤L := div_nonneg (sub_nonneg.mpr hi) den.le
  have r0 : 0≤R := div_nonneg (sub_nonneg.mpr lo) den.le
  have sum : L+R=p.1 := by dsimp [L,R]; field_simp; ring
  have y : L*l+R*r=p.2 := by dsimp [L,R]; field_simp; ring
  let wl := quad a b c l*L
  let wr := quad a b c r*R
  have left0 : 0≤wl := mul_nonneg ql.le l0
  have right0 : 0≤wr := mul_nonneg qr.le r0
  have terms : wl+wr=chord a b c l r p := by
    dsimp [wl,wr,quad,chord,L,R]; field_simp; ring
  have slack : 0≤1-wl-wr := by linarith only [terms,limit]
  let w : Fin 3 → ℝ := ![1-wl-wr,wl,wr]
  let v : Fin 3 → Plane := ![0,rim a b c l,rim a b c r]
  have inside (i : Fin 3) : v i∈cell a b c l r := by
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [v]
  have comb : ∑ i,w i • v i ∈ cell a b c l r :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => by fin_cases i <;> first | exact slack | exact left0 | exact right0)
      (by change (∑ i,w i)=1; rw [Fin.sum_univ_three]; change 1-wl-wr+wl+wr=1; ring)
      (fun i _ => inside i)
  suffices eq : (∑ i,w i • v i)=p by exact eq ▸ comb
  rw [Fin.sum_univ_three]
  ext
  · change (1-wl-wr)*0+wl*(quad a b c l)⁻¹+wr*(quad a b c r)⁻¹=p.1
    simpa [wl,wr,ql.ne',qr.ne',mul_assoc,mul_comm,mul_left_comm] using sum
  · change (1-wl-wr)*0+wl*(l*(quad a b c l)⁻¹)+wr*(r*(quad a b c r)⁻¹)=p.2
    simpa [wl,wr,ql.ne',qr.ne',mul_assoc,mul_comm,mul_left_comm] using y

end
end T21.PlanarFan
