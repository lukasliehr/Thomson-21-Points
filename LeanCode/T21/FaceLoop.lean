import T21.FacePack

/-! # What a passed check of the faces says about every lane -/
namespace T21.Face
open K

/-! ### Forced evaluation and lists of faces -/
theorem force_eq (e : ℕ) (f : ℕ → Bool) : force e f = f e := rfl
theorem rec_and {a b : Bool} (h : (Bool.rec false b a : Bool) = true) : a = true ∧ b = true := by cases a <;> simp_all
theorem allF_sound {g : Fa → Bool} {l : List Fa} (h : allF g l = true) : ∀ f ∈ l, g f = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := rec_and (show (Bool.rec false (allF g l) (g a) : Bool) = true from h)
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.1
    · exact ih h.2 f hf

/-! ### Tables as lists -/
structure Sl where
  (a t1 t2 t3 : ℕ)
structure Cl where
  (x y0 y1 z0 z1 z2 : ℕ)
structure Tl where
  (t1 t2 t3 c : ℕ)
def s0 : Sl := ⟨0, 0, 0, 0⟩
def c0 : Cl := ⟨0, 0, 0, 0, 0, 0⟩
def t0 : Tl := ⟨0, 0, 0, 0⟩
def rl : Raw → List Sl
  | .nil => []
  | .cons a t1 t2 t3 T => ⟨a, t1, t2, t3⟩ :: rl T
def cl : Cf → List Cl
  | .nil => []
  | .cons x y0 y1 z0 z1 z2 T => ⟨x, y0, y1, z0, z1, z2⟩ :: cl T
def tl : Slab → List Tl
  | .nil => []
  | .cons t1 t2 t3 c T => ⟨t1, t2, t3, c⟩ :: tl T

/-- The common part of a slab. -/
def comb (p : Pr) (m : ℕ) (s : Sl) (c : Cl) : ℕ :=
  m * s.a + (p.k * c.x + (p.b0 * c.y0 + (p.b1 * c.y1 + (p.m0 * c.z0 + (p.m1 * c.z1 + p.m2 * c.z2)))))

theorem mk_sound {p : Pr} {m : ℕ} {R : Raw} {C : Cf} {f : Slab → Bool} (h : mk p m R C f = true) (l : (cl C).length = (rl R).length) :
    ∃ T, f T = true ∧ (tl T).length = (rl R).length ∧ ∀ i < (rl R).length, (tl T).getD i t0 =
      ⟨((rl R).getD i s0).t1, ((rl R).getD i s0).t2, ((rl R).getD i s0).t3, comb p m ((rl R).getD i s0) ((cl C).getD i c0)⟩ := by
  induction R generalizing C f with
  | nil => exact ⟨.nil, h, rfl, by simp [rl]⟩
  | cons a t1 t2 t3 R ih =>
    cases C with
    | nil => simp [rl, cl] at l
    | cons x y0 y1 z0 z1 z2 C =>
      obtain ⟨T, h1, h2, h3⟩ := ih (C := C) (f := fun T => f (.cons t1 t2 t3 (comb p m ⟨a, t1, t2, t3⟩ ⟨x, y0, y1, z0, z1, z2⟩) T)) h
        (by simpa [rl, cl] using l)
      refine ⟨_, h1, by simp [tl, rl, h2], fun i hi => ?_⟩
      cases i with
      | zero => simp [tl, rl, cl]
      | succ i => simpa [tl, rl, cl] using h3 i (by simpa [rl] using hi)

theorem go_sound {rp top d1 d2 d3 E : ℕ} {T : Slab} {w : ℕ} (h : go rp top d1 d2 d3 E T w = true) : ∀ i < (tl T).length,
    Nat.land top (d1 * ((tl T).getD i t0).t1 + (d2 * ((tl T).getD i t0).t2 + (d3 * ((tl T).getD i t0).t3 + (((tl T).getD i t0).c +
      (E + rp * lane w i))))) = top := by
  induction T generalizing w with
  | nil => simp [tl]
  | cons t1 t2 t3 c T ih =>
    have h := rec_and (show (Bool.rec false (go rp top d1 d2 d3 E T (w >>> 64)) (Nat.beq (Nat.land top (d1 * t1 + (d2 * t2 + (d3 * t3 + (c +
      (E + rp * Nat.mod w 18446744073709551616)))))) top) : Bool) = true from h)
    intro i hi
    cases i with
    | zero =>
      have := Nat.eq_of_beq_eq_true h.1
      have e : lane w 0 = Nat.mod w 18446744073709551616 := by rw [lane_eq, pow_zero, Nat.div_one]; rfl
      simpa [tl, e] using this
    | succ i =>
      have := ih h.2 i (by simpa [tl] using hi)
      have e : lane (w >>> 64) i = lane w (i + 1) := by rw [lane_succ, Nat.shiftRight_eq_div_pow]
      rw [e] at this
      simpa [tl] using this

/-! ### All lanes of one slab -/
/-- A table with `M` rows and lanes below `2^36`. -/
def Small (M x : ℕ) : Prop := x < 18446744073709551616 ^ (M * 40) ∧ ∀ t < M * 40, lane x t < 68719476736
structure TabP (R : Raw) (C : Cf) (N M : ℕ) : Prop where
  lr : (rl R).length = N
  lc : (cl C).length = N
  r : ∀ i < N, Small M ((rl R).getD i s0).a ∧ Small M ((rl R).getD i s0).t1 ∧ Small M ((rl R).getD i s0).t2 ∧ Small M ((rl R).getD i s0).t3
  c : ∀ i < N, Small M ((cl C).getD i c0).x ∧ Small M ((cl C).getD i c0).y0 ∧ Small M ((cl C).getD i c0).y1 ∧
    Small M ((cl C).getD i c0).z0 ∧ Small M ((cl C).getD i c0).z1 ∧ Small M ((cl C).getD i c0).z2
structure PrP (p : Pr) (m : ℕ) : Prop where
  m : m < 4194304
  k : p.k < 4194304
  b0 : p.b0 < 4194304
  b1 : p.b1 < 4194304
  m0 : p.m0 < 4194304
  m1 : p.m1 < 4194304
  m2 : p.m2 < 4194304
/-- The common part in lane `t`. -/
def combL (p : Pr) (m : ℕ) (s : Sl) (c : Cl) (t : ℕ) : ℕ :=
  m * lane s.a t + (p.k * lane c.x t + (p.b0 * lane c.y0 t + (p.b1 * lane c.y1 t + (p.m0 * lane c.z0 t + (p.m1 * lane c.z1 t + p.m2 * lane c.z2 t)))))

theorem mul_small {a x : ℕ} (ha : a < 4194304) (hx : x < 68719476736) : a * x ≤ 288230376151711744 :=
  (Nat.mul_le_mul ha.le hx.le).trans (by norm_num)

theorem slab_lanes {p : Pr} {m : ℕ} (hp : PrP p m) {R : Raw} {C : Cf} {N M : ℕ} (hT : TabP R C N M) {rp top d1 d2 d3 E w : ℕ}
    (hr : rp = mat M 40 fun _ _ => 1) (ht : top = mat M 40 fun _ _ => 9223372036854775808) (h1 : d1 < 4194304) (h2 : d2 < 4194304) (h3 : d3 < 4194304)
    {e : ℕ → ℕ → ℕ} (hE : E = mat M 40 e) (be : ∀ j < M, ∀ k < 40, e j k ≤ 9223372036854775808 + 576460752303423488)
    {i : ℕ} (hi : i < N) (bw : lane w i < 288230376151711744)
    (h : Nat.land top (d1 * ((rl R).getD i s0).t1 + (d2 * ((rl R).getD i s0).t2 + (d3 * ((rl R).getD i s0).t3 +
      (comb p m ((rl R).getD i s0) ((cl C).getD i c0) + (E + rp * lane w i))))) = top) {j k : ℕ} (hj : j < M) (hk : k < 40) :
    9223372036854775808 ≤ d1 * lane ((rl R).getD i s0).t1 (40 * j + k) + (d2 * lane ((rl R).getD i s0).t2 (40 * j + k) +
      (d3 * lane ((rl R).getD i s0).t3 (40 * j + k) + (combL p m ((rl R).getD i s0) ((cl C).getD i c0) (40 * j + k) + (e j k + lane w i)))) := by
  obtain ⟨ra, r1, r2, r3⟩ := hT.r i hi
  obtain ⟨cx, y0, y1, z0, z1, z2⟩ := hT.c i hi
  generalize (rl R).getD i s0 = s at *
  generalize (cl C).getD i c0 = c at *
  generalize lane w i = v at *
  obtain ⟨a, t1, t2, t3⟩ := s
  obtain ⟨x, y0', y1', z0', z1', z2'⟩ := c
  simp only [comb, combL] at *
  rw [hE, hr, ht, mat_lanes ra.1, mat_lanes r1.1, mat_lanes r2.1, mat_lanes r3.1, mat_lanes cx.1, mat_lanes y0.1, mat_lanes y1.1, mat_lanes z0.1,
    mat_lanes z1.1, mat_lanes z2.1, mul_comm _ v] at h
  simp only [mat_mul, mat_add, mul_one] at h
  have bd : ∀ t < M * 40, d1 * lane t1 t + (d2 * lane t2 t + (d3 * lane t3 t + (m * lane a t + (p.k * lane x t + (p.b0 * lane y0' t + (p.b1 * lane y1' t +
      (p.m0 * lane z0' t + (p.m1 * lane z1' t + p.m2 * lane z2' t))))) + (e (t / 40) (t % 40) + v)))) < 18446744073709551616 := fun t ht => by
    have := mul_small h1 (r1.2 t ht)
    have := mul_small h2 (r2.2 t ht)
    have := mul_small h3 (r3.2 t ht)
    have := mul_small hp.m (ra.2 t ht)
    have := mul_small hp.k (cx.2 t ht)
    have := mul_small hp.b0 (y0.2 t ht)
    have := mul_small hp.b1 (y1.2 t ht)
    have := mul_small hp.m0 (z0.2 t ht)
    have := mul_small hp.m1 (z1.2 t ht)
    have := mul_small hp.m2 (z2.2 t ht)
    have := be (t / 40) (Nat.div_lt_of_lt_mul (by omega)) (t % 40) (Nat.mod_lt _ (by norm_num))
    omega
  have Q := top_sound (n := M * 40) (f := fun t => _) (fun t ht => ?_) h (40 * j + k) (by omega)
  · have e1 : (40 * j + k) / 40 = j := by omega
    have e2 : (40 * j + k) % 40 = k := by omega
    simpa only [e1, e2] using Q
  · have := bd t ht
    simpa only [Nat.div_add_mod] using this
end T21.Face
#print axioms T21.Face.mk_sound
#print axioms T21.Face.go_sound
#print axioms T21.Face.slab_lanes
