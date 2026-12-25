import T21.QuadRootE
import T21.QuadRootK
import T21.QuadScal
import T21.OneE0

/-! # Four-point certificates: roots and zonal sums are nonnegative

`root_sound`: the messages of a root, its unary parts and its constant have a nonnegative sum; the directions seen from the point `Y r` are plane vectors, and the
kernels of order `k` are scalar products of `k`-th powers of complex numbers. `zon_sound`: the same for a zonal sum. -/
noncomputable section
namespace T21.Quad
open Finset K
open scoped RealInnerProductSpace

/-! ### Positivity -/
theorem sq_pairs (φ : Label → ℝ) : 2 * ∑ e ∈ E, φ e.1 * φ e.2 + ∑ j, φ j ^ 2 = (∑ j, φ j) ^ 2 := by
  have h := sum_eq_diag_pairs (fun i j => φ i * φ j) fun i j => mul_comm _ _
  rw [pairs_eq] at h
  have e : ∑ i, ∑ j, φ i * φ j = (∑ j, φ j) ^ 2 := by rw [sq, sum_mul_sum]
  rw [e] at h
  rw [h, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => sq _

/-- digit of a column, zero outside -/
def dz (w : ℕ) (C : Col) (i : ℕ) : ℤ := if i < C.n then dig w C.D i else 0
theorem dotZ_dz (w : ℕ) {C C' : Col} {M : ℕ} (h : C.n ≤ M) : dotZ w C C' = ∑ i ∈ range M, dz w C i * dz w C' i := by
  rw [dotZ]
  refine sum_subset_zero_on_sdiff (range_subset_range.mpr ((min_le_left _ _).trans h)) (fun i hi => ?_) fun i hi => ?_
  · have h2 := (mem_sdiff.1 hi).2
    rw [mem_range, lt_min_iff, not_and_or] at h2
    rcases h2 with h2 | h2 <;> simp [dz, h2]
  · obtain ⟨a, b⟩ := lt_min_iff.mp (mem_range.1 hi)
    rw [dz, dz, if_pos a, if_pos b]
def fz (K : RB) (nd a : ℕ) (x : ℝ) (i j : ℕ) : ℝ := ∑ d ∈ range nd, (dz K.w (cl K j d) i : ℝ) * x ^ (d + a)
theorem aE_fz {K : RB} {M : ℕ} (h : ∀ j d, (cl K j d).n ≤ M) (nd a j l : ℕ) (x y : ℝ) : aE K nd a j l x y = ∑ i ∈ range M, fz K nd a x i j * fz K nd a y i l := by
  have e : ∀ i, fz K nd a x i j * fz K nd a y i l = ∑ d ∈ range nd, ∑ e ∈ range nd, (dz K.w (cl K j d) i * dz K.w (cl K l e) i : ℝ) * (x ^ (d + a) * y ^ (e + a)) := fun i => by
    rw [fz, fz, sum_mul_sum]; exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
  rw [sum_congr rfl fun i _ => e i, sum_comm, aE]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [dotZ_dz K.w (h j d)]; push_cast; rw [sum_mul]

/-- scalar products of the column `g` with the columns of the label `j` -/
def gE (K : RB) (g : Col) (nd a j : ℕ) (x : ℝ) : ℝ := ∑ d ∈ range nd, (dotZ K.w g (cl K j d) : ℝ) * x ^ (d + a)
theorem gE_fz {K : RB} {g : Col} {M : ℕ} (hg : g.n ≤ M) (nd a j : ℕ) (x : ℝ) : gE K g nd a j x = ∑ i ∈ range M, (dz K.w g i : ℝ) * fz K nd a x i j := by
  have e : ∀ i, (dz K.w g i : ℝ) * fz K nd a x i j = ∑ d ∈ range nd, (dz K.w g i * dz K.w (cl K j d) i : ℝ) * x ^ (d + a) := fun i => by
    rw [fz, mul_sum]; exact sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl fun i _ => e i, sum_comm, gE]
  refine sum_congr rfl fun d _ => ?_
  rw [dotZ_dz K.w hg]; push_cast; rw [sum_mul]

/-- a sum of squares over the digits -/
theorem psd_gen {M : ℕ} (φ : ℕ → Label → ℝ) (P : Label → Label → ℝ) (h : ∀ j l, P j l = ∑ i ∈ range M, φ i j * φ i l) :
    0 ≤ 2 * ∑ e ∈ E, P e.1 e.2 + ∑ j, P j j := by
  have a1 : ∑ e ∈ E, P e.1 e.2 = ∑ i ∈ range M, ∑ e ∈ E, φ i e.1 * φ i e.2 := by rw [sum_congr rfl fun e _ => h e.1 e.2, sum_comm]
  have a2 : ∑ j, P j j = ∑ i ∈ range M, ∑ j, φ i j ^ 2 := by rw [sum_congr rfl fun j _ => h j j, sum_comm]; simp only [sq]
  have e : 2 * ∑ e ∈ E, P e.1 e.2 + ∑ j, P j j = ∑ i ∈ range M, (∑ j, φ i j) ^ 2 := by
    rw [sum_congr rfl fun i _ => (sq_pairs (φ i)).symm, sum_add_distrib, ← mul_sum, a1, a2]
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _
theorem psd_gen0 {M : ℕ} (φ : ℕ → Label → ℝ) (P : Label → Label → ℝ) (h : ∀ j l, P j l = ∑ i ∈ range M, φ i j * φ i l) (γ : ℕ → ℝ) (Q : Label → ℝ)
    (h' : ∀ j, Q j = ∑ i ∈ range M, γ i * φ i j) : 0 ≤ 2 * ∑ e ∈ E, P e.1 e.2 + ∑ j, (P j j + 2 * Q j) + ∑ i ∈ range M, γ i * γ i := by
  have e : 2 * ∑ e ∈ E, P e.1 e.2 + ∑ j, (P j j + 2 * Q j) + ∑ i ∈ range M, γ i * γ i = ∑ i ∈ range M, (γ i + ∑ j, φ i j) ^ 2 := by
    have s : ∀ i, (γ i + ∑ j, φ i j) ^ 2 = 2 * ∑ e ∈ E, φ i e.1 * φ i e.2 + ∑ j, φ i j ^ 2 + 2 * ∑ j, γ i * φ i j + γ i * γ i := fun i => by
      rw [← mul_sum]; linear_combination -(sq_pairs (φ i))
    have a1 : ∑ e ∈ E, P e.1 e.2 = ∑ i ∈ range M, ∑ e ∈ E, φ i e.1 * φ i e.2 := by rw [sum_congr rfl fun e _ => h e.1 e.2, sum_comm]
    have a2 : ∑ j, P j j = ∑ i ∈ range M, ∑ j, φ i j ^ 2 := by rw [sum_congr rfl fun j _ => h j j, sum_comm]; simp only [sq]
    have a3 : ∑ j, Q j = ∑ i ∈ range M, ∑ j, γ i * φ i j := by rw [sum_congr rfl fun j _ => h' j, sum_comm]
    have b1 : ∑ j, (P j j + 2 * Q j) = ∑ j, P j j + 2 * ∑ j, Q j := by rw [sum_add_distrib, ← mul_sum]
    rw [sum_congr rfl fun i _ => s i, b1, a1, a2, a3, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem blk_psd {K : RB} {M : ℕ} (h : ∀ j d, (cl K j d).n ≤ M) (nd a : ℕ) (x c : Label → ℝ) :
    0 ≤ 2 * ∑ e ∈ E, aE K nd a e.1.val e.2.val (x e.1) (x e.2) * (c e.1 * c e.2) + ∑ j : Label, aE K nd a j.val j.val (x j) (x j) * (c j * c j) :=
  psd_gen (fun i j => fz K nd a (x j) i j.val * c j) (fun j l => aE K nd a j.val l.val (x j) (x l) * (c j * c l)) fun j l => by
    rw [aE_fz h, sum_mul]; exact sum_congr rfl fun i _ => by ring
theorem blk_psd0 {K : RB} {M : ℕ} (h : ∀ j d, (cl K j d).n ≤ M) {g : Col} (hg : g.n ≤ M) (nd a : ℕ) (x : Label → ℝ) :
    0 ≤ 2 * ∑ e ∈ E, aE K nd a e.1.val e.2.val (x e.1) (x e.2) + ∑ j : Label, (aE K nd a j.val j.val (x j) (x j) + 2 * gE K g nd a j.val (x j)) + (dotZ K.w g g : ℝ) := by
  have := psd_gen0 (fun i j => fz K nd a (x j) i j.val) (fun j l => aE K nd a j.val l.val (x j) (x l)) (fun j l => aE_fz h ..) (fun i => (dz K.w g i : ℝ)) (fun j => gE K g nd a j.val (x j))
    fun j => gE_fz hg ..
  rwa [show (∑ i ∈ range M, (dz K.w g i : ℝ) * dz K.w g i) = (dotZ K.w g g : ℝ) by rw [dotZ_dz K.w hg]; push_cast; rfl] at this

/-- plane coordinates of the points seen from `Y r` -/
theorem frame_ex {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (r : Label) : ∃ α β : Label → ℝ, ∀ j l, ⟪Y j, Y l⟫ = ⟪Y r, Y j⟫ * ⟪Y r, Y l⟫ + (α j * α l + β j * β l) := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 => Y r) := by
    refine ⟨fun _ => hY r, fun i j hij => absurd (Subtype.ext ?_) hij⟩
    rw [Set.mem_singleton_iff.mp i.2, Set.mem_singleton_iff.mp j.2]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = Y r := hb 0 rfl
  refine ⟨fun j => ⟪b 1, Y j⟫, fun j => ⟪b 2, Y j⟫, fun j l => ?_⟩
  rw [← b.sum_inner_mul_inner (Y j) (Y l), Fin.sum_univ_three, h0, real_inner_comm (Y r) (Y j), real_inner_comm (b 1) (Y j), real_inner_comm (b 2) (Y j)]
  ring

/-! ### Roots -/
def cf1 (m s : ℕ) (c : ℤ) : ℤ := m * (2 ^ (2 * s) * c)
/-- unary part of a root at the label `j` -/
def rtU (R : RD) (j : ℕ) (x u : ℝ) : ℝ :=
  (cf1 R.m R.K0.s 64000000000000000000000000000000000000 : ℝ) * (aE R.K0 3 1 j j x x + 2 * gE R.K0 R.g 3 1 j x)
    + (cf1 R.m R.K1.s 16000000000000000000000000 : ℝ) * (aE R.K1 3 0 j j x x * (4000000000000 - u * u))
    + (cf1 R.m R.K2.s 4000000000000 : ℝ) * (aE R.K2 2 0 j j x x * (4000000000000 - u * u) ^ 2)
    + (cf1 R.m R.K3.s 1 : ℝ) * (aE R.K3 1 0 j j x x * (4000000000000 - u * u) ^ 3)
/-- constant of a root -/
def rtC (R : RD) : ℤ := cf1 R.m R.K0.s 64000000000000000000000000000000000000 * dotZ R.K0.w R.g R.g

/-- the four orders together, numbers instead of sums -/
theorem rtE_real {R : RD} {j l : ℕ} {x y a a' α β α' β' : ℝ} (D : 1 - a ^ 2 = α ^ 2 + β ^ 2) (D' : 1 - a' ^ 2 = α' ^ 2 + β' ^ 2) :
    rtE R j l x y (2000000 * a) (2000000 * a') (2000000 * (a * a' + (α * α' + β * β')))
      = R.m * 2 ^ (2 * R.K0.s) * 64000000000000000000000000000000000000 * (2 * aE R.K0 3 1 j l x y)
        + R.m * 2 ^ (2 * R.K1.s) * 64000000000000000000000000000000000000 * (2 * (aE R.K1 3 0 j l x y * (α * α')) + 2 * (aE R.K1 3 0 j l x y * (β * β')))
        + R.m * 2 ^ (2 * R.K2.s) * 64000000000000000000000000000000000000 * (2 * (aE R.K2 2 0 j l x y * ((α ^ 2 - β ^ 2) * (α' ^ 2 - β' ^ 2))) + 2 * (aE R.K2 2 0 j l x y * ((2 * α * β) * (2 * α' * β'))))
        + R.m * 2 ^ (2 * R.K3.s) * 64000000000000000000000000000000000000 * (2 * (aE R.K3 1 0 j l x y * ((α ^ 3 - 3 * α * β ^ 2) * (α' ^ 3 - 3 * α' * β' ^ 2)))
          + 2 * (aE R.K3 1 0 j l x y * ((3 * α ^ 2 * β - β ^ 3) * (3 * α' ^ 2 * β' - β' ^ 3)))) := by
  have H : rtH (2000000 * a) (2000000 * a') (2000000 * (a * a' + (α * α' + β * β'))) = 4000000000000 * (α * α' + β * β') := by rw [rtH]; push_cast; ring
  have Q : rtR (2000000 * a) (2000000 * a') = 16000000000000000000000000 * ((α ^ 2 + β ^ 2) * (α' ^ 2 + β' ^ 2)) := by rw [← D, ← D', rtR]; push_cast; ring
  simp only [rtE, rt3, rt2, H, Q, cf]
  generalize aE R.K0 3 1 j l x y = a0
  generalize aE R.K1 3 0 j l x y = a1
  generalize aE R.K2 2 0 j l x y = a2
  generalize aE R.K3 1 0 j l x y = a3
  push_cast; ring
theorem rtU_real {R : RD} {j : ℕ} {x a α β : ℝ} (D : 1 - a ^ 2 = α ^ 2 + β ^ 2) : rtU R j x (2000000 * a)
      = R.m * 2 ^ (2 * R.K0.s) * 64000000000000000000000000000000000000 * (aE R.K0 3 1 j j x x + 2 * gE R.K0 R.g 3 1 j x)
        + R.m * 2 ^ (2 * R.K1.s) * 64000000000000000000000000000000000000 * (aE R.K1 3 0 j j x x * (α * α) + aE R.K1 3 0 j j x x * (β * β))
        + R.m * 2 ^ (2 * R.K2.s) * 64000000000000000000000000000000000000 * (aE R.K2 2 0 j j x x * ((α ^ 2 - β ^ 2) * (α ^ 2 - β ^ 2)) + aE R.K2 2 0 j j x x * ((2 * α * β) * (2 * α * β)))
        + R.m * 2 ^ (2 * R.K3.s) * 64000000000000000000000000000000000000 * (aE R.K3 1 0 j j x x * ((α ^ 3 - 3 * α * β ^ 2) * (α ^ 3 - 3 * α * β ^ 2))
          + aE R.K3 1 0 j j x x * ((3 * α ^ 2 * β - β ^ 3) * (3 * α ^ 2 * β - β ^ 3))) := by
  have W : (4000000000000 : ℝ) - 2000000 * a * (2000000 * a) = 4000000000000 * (α ^ 2 + β ^ 2) := by rw [← D]; ring
  simp only [rtU, W, cf1]
  generalize aE R.K0 3 1 j j x x = a0
  generalize aE R.K1 3 0 j j x x = a1
  generalize aE R.K2 2 0 j j x x = a2
  generalize aE R.K3 1 0 j j x x = a3
  push_cast; ring

/-- **A root.** -/
theorem root_sound {R : RD} (h : rdOk R = true) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (r : Label) (x : Label → ℝ) :
    0 ≤ ∑ e ∈ E, rtE R e.1.val e.2.val (x e.1) (x e.2) (2000000 * ⟪Y r, Y e.1⟫) (2000000 * ⟪Y r, Y e.2⟫) (2000000 * ⟪Y e.1, Y e.2⟫)
      + ∑ j : Label, rtU R j.val (x j) (2000000 * ⟪Y r, Y j⟫) + rtC R := by
  obtain ⟨α, β, F⟩ := frame_ex hY r
  simp only [rdOk, Bool.and_eq_true] at h
  have k0 := (rbOk_spec h.1.1.1.2).2; have k1 := (rbOk_spec h.1.1.2).2; have k2 := (rbOk_spec h.1.2).2; have k3 := (rbOk_spec h.2).2
  have D : ∀ j, 1 - ⟪Y r, Y j⟫ ^ 2 = α j ^ 2 + β j ^ 2 := fun j => by
    have := F j j
    rw [real_inner_self_eq_norm_sq, hY j] at this
    linear_combination this
  have p0 := blk_psd0 (M := 64 + R.g.n) (fun j d => (k0 j d).trans (Nat.le_add_right ..)) (g := R.g) (Nat.le_add_left ..) 3 1 x
  have p1 := add_nonneg (blk_psd k1 3 0 x α) (blk_psd k1 3 0 x β)
  have p2 := add_nonneg (blk_psd k2 2 0 x fun j => α j ^ 2 - β j ^ 2) (blk_psd k2 2 0 x fun j => 2 * α j * β j)
  have p3 := add_nonneg (blk_psd k3 1 0 x fun j => α j ^ 3 - 3 * α j * β j ^ 2) (blk_psd k3 1 0 x fun j => 3 * α j ^ 2 * β j - β j ^ 3)
  have w : ∀ s : ℕ, (0 : ℝ) ≤ R.m * 2 ^ (2 * s) * 64000000000000000000000000000000000000 := fun s => by positivity
  have t := add_nonneg (add_nonneg (add_nonneg (mul_nonneg (w R.K0.s) p0) (mul_nonneg (w R.K1.s) p1)) (mul_nonneg (w R.K2.s) p2)) (mul_nonneg (w R.K3.s) p3)
  refine t.trans_eq ?_
  have e1 : ∀ e : Label × Label, rtE R e.1.val e.2.val (x e.1) (x e.2) (2000000 * ⟪Y r, Y e.1⟫) (2000000 * ⟪Y r, Y e.2⟫) (2000000 * ⟪Y e.1, Y e.2⟫) = _ :=
    fun e => (congrArg (fun w => rtE R e.1.val e.2.val (x e.1) (x e.2) (2000000 * ⟪Y r, Y e.1⟫) (2000000 * ⟪Y r, Y e.2⟫) (2000000 * w)) (F e.1 e.2)).trans (rtE_real (D e.1) (D e.2))
  have e2 : ∀ j : Label, rtU R j.val (x j) (2000000 * ⟪Y r, Y j⟫) = _ := fun j => rtU_real (D j)
  rw [sum_congr rfl fun e _ => e1 e, sum_congr rfl fun j _ => e2 j]
  simp only [sum_add_distrib, ← mul_sum, rtC, cf1]
  push_cast; ring
end T21.Quad
#print axioms T21.Quad.root_sound
