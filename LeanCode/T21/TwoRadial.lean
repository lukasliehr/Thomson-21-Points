import T21.TwoRadialTable
import T21.TwoPackSound
import T21.TwoShift

/-! The radial tables contain the derivatives of the Legendre polynomials at `1 - r^2/2`. -/
noncomputable section
namespace T21.Two
open Zonal

/-- `4398046511104 = 2^42`. -/
def IsRad (k l : ℕ) (r : Poly) : Prop := ∀ x, ev r x = 4398046511104 * D l k (1 - x^2/2)

theorem radOk_sound {X H : ℤ} (hX : X = 2 * H) {q r : Poly} (h : radOk X H q r = true) (x : ℝ) :
    ev r x = 2097152 * ev q (1 - x^2/2) := by
  simp only [radOk, Bool.and_eq_true, beq_iff_eq] at h
  have R := Rel.hom (Rel.of X [2, 0, -1]) (Rel.of X [2]) q
  have Z := (((R.1.smul 2097152).add ((R.2.mul (Rel.of X r)).smul (-1))).zero hX h.1 h.2) x
  have e := homO_at x (ev [2, 0, -1] x) (ev [2] x) q (y := 1 - x^2/2) (by
    simp only [ev_cons, ev_nil]; push_cast; ring)
  rw [e.1, e.2] at Z
  have two : (0 : ℝ) < ev [2] x ^ q.length := by simp
  push_cast at Z
  have : ev [2] x ^ q.length * (2097152 * ev q (1 - x^2/2) - ev r x) = 0 := by linarith
  rcases mul_eq_zero.mp this with a | a
  · exact absurd a two.ne'
  · linarith

theorem ders_leg {k l : ℕ} (hk : k ≤ 3) {q : Poly} (hq : IsLeg l q) (x : ℝ) :
    ev (ders k q) x = 2097152 * D l k x := by
  interval_cases k
  · exact hq x
  · exact hq.der x
  · exact hq.der2 x
  · exact hq.der3 x

theorem radAll_sound {X H : ℤ} (hX : X = 2 * H) {k : ℕ} (hk : k ≤ 3) (qs rs : List Poly) (n : ℕ)
    (hq : ∀ i (hi : i < qs.length), IsLeg (n + i) qs[i]) (h : radAll X H k qs rs = true)
    (i : ℕ) (hi : i < rs.length) : IsRad k (n + i) rs[i] := by
  induction qs generalizing rs n i with
  | nil => cases rs with
    | nil => simp at hi
    | cons r rs => simp [radAll] at h
  | cons q qs ih => cases rs with
    | nil => simp at hi
    | cons r rs =>
      simp only [radAll, Bool.and_eq_true] at h
      cases i with
      | zero =>
        intro x
        have a := radOk_sound hX h.1 x
        have b := ders_leg hk (hq 0 (by simp)) (1 - x^2/2)
        simp only [List.getElem_cons_zero] at b ⊢
        rw [a, b]; ring
      | succ i =>
        have a := ih rs (n+1) (fun i hi => by
          have := hq (i+1) (by simpa using hi)
          simpa [add_assoc, add_comm 1 i] using this) h.2 i (by simpa using hi)
        simpa [add_assoc, add_comm 1 i] using a

def rads : ℕ → List Poly
  | 0 => rad0
  | 1 => rad1
  | 2 => rad2
  | 3 => rad3
  | _ => []

theorem rads_length (k : ℕ) (hk : k ≤ 3) : (rads k).length = 22 := by interval_cases k <;> rfl

theorem isRad (k l : ℕ) (hk : k ≤ 3) (hl : l < 22) :
    IsRad k l ((rads k)[l]'(by rw [rads_length k hk]; exact hl)) := by
  have g : ∀ i (hi : i < leg.length), IsLeg (0 + i) leg[i] := by
    intro i hi x; rw [zero_add]; exact leg_eq i (by rw [leg_length] at hi; exact hi) x
  have h : ∀ {X H : ℤ}, X = 2 * H → radAll X H k leg (rads k) = true →
      IsRad k l ((rads k)[l]'(by rw [rads_length k hk]; exact hl)) := by
    intro X H hX h
    simpa using radAll_sound hX hk leg (rads k) 0 g h l (by rw [rads_length k hk]; exact hl)
  interval_cases k
  · exact h (by norm_num) rad0_ok
  · exact h (by norm_num) rad1_ok
  · exact h (by norm_num) rad2_ok
  · exact h (by norm_num) rad3_ok

/-- `∑ c_l P_l^(k)`. -/
def serD (k : ℕ) (c : List ℤ) (x : ℝ) : ℝ := ∑ l ∈ Finset.range c.length, (c.getD l 0 : ℝ) * D l k x

theorem ser_eq (c : List ℤ) (x : ℝ) : ser c x = serD 0 c x := rfl

theorem linO_at (x s : ℝ) (c : List ℤ) (ps : List Poly) (f : ℕ → ℝ) (h : c.length ≤ ps.length)
    (hp : ∀ i (hi : i < ps.length), ev ps[i] x = s * f i) :
    linO (at' x) c ps = s * ∑ l ∈ Finset.range c.length, (c.getD l 0 : ℝ) * f l := by
  induction c generalizing ps f with
  | nil => simp [linO, at']
  | cons a c ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      have h0 := hp 0 (by simp)
      have t := ih ps (fun i => f (i + 1)) (by simpa using h) (fun i hi =>
        hp (i + 1) (by simpa using hi))
      have e : linO (at' x) (a :: c) (p :: ps) = a * ev p x + linO (at' x) c ps := rfl
      simp only [List.getElem_cons_zero] at h0
      rw [e, h0, t, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem lin_rad (k : ℕ) (hk : k ≤ 3) (c : List ℤ) (hc : c.length ≤ 22) (x : ℝ) :
    linO (at' x) c (rads k) = 4398046511104 * serD k c (1 - x^2/2) :=
  linO_at x _ c _ (fun l => D l k (1 - x^2/2)) (by rw [rads_length k hk]; exact hc) (fun i hi => by
    exact isRad k i hk (by rw [rads_length k hk] at hi; exact hi) x)

theorem lin_leg (c : List ℤ) (hc : c.length ≤ 22) (x : ℝ) :
    linO (at' x) c leg = 2097152 * serD 0 c x :=
  linO_at x _ c _ (fun l => D l 0 x) (by rw [leg_length]; exact hc) (fun i hi => by
    exact leg_eq i (by rw [leg_length] at hi; exact hi) x)

end T21.Two
