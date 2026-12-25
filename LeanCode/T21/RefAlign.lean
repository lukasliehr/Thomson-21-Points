import T21.RefAlign0
import T21.RefStat

/-! A04 of the blueprint: alignment with the critical configuration. -/

namespace T21.Ref
open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section

/-- `G_X(Y)`, D03. -/
def gram (X Y : Config) : ℝ := ∑ i, ∑ j, if i < j then (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2 else 0

/-- The squared norm of a displacement. -/
def mass (d : Config) : ℝ := ∑ i, ‖d i‖ ^ 2

theorem gram_full {X Y : Config} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) :
    ∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2 = 2 * gram X Y := by
  let f := fun i j => (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2
  have diag (i) : f i i = 0 := by simp [f, real_inner_self_eq_norm_sq, hx, hy]
  have sym (i j) : f j i = f i j := by simp only [f, real_inner_comm (Y j) (Y i), real_inner_comm (X j) (X i)]
  rw [gram]
  change (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, if i < j then f i j else 0
  rw [sum_diag_cross univ f]
  simp only [diag, sum_const_zero, zero_add, mul_sum, mul_ite, mul_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h, two_mul, sym i j]

/-- A lower bound of the second moments: `m |v|² ≤ ∑ᵢ ⟪Xᵢ, v⟫²`. For the reference `m = 6.98 (balls: 6.977 to 6.998)` (`T21/RefFrame.lean`). -/
def Frame (m : ℝ) (X : Config) : Prop := ∀ v : V, m * ‖v‖ ^ 2 ≤ ∑ i, ⟪X i, v⟫ ^ 2

/-! ## Alignment -/

private theorem dot_inner (x y : V) : Align.dot x.ofLp y.ofLp = ⟪x, y⟫ := by
  simp [Align.dot, PiLp.inner_apply, mul_comm]

private theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) :
    ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

private def orthEquiv {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f
    (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
       simp only [toLpLin_apply, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)

/-- Orthogonality of a displacement to the rotations: `∑ xᵢ × dᵢ = 0`. -/
def Gauge (X d : Config) : Prop := ∀ k l : Fin 3, ∑ i, d i k * X i l = ∑ i, d i l * X i k

theorem inner_sum_bound (d : Config) : ∑ i, ∑ j, ⟪d i, d j⟫ ^ 2 ≤ mass d ^ 2 :=
  calc
    _ ≤ ∑ i, ∑ j, ‖d i‖ ^ 2 * ‖d j‖ ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        simpa only [sq_abs, mul_pow] using
          (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (abs_real_inner_le_norm (d i) (d j))
    _ = _ := by rw [mass, sq (∑ i, ‖d i‖ ^ 2), sum_mul_sum]

/-- The bounds of A04 in coordinates. -/
theorem procrustes (p y : Fin 21 → Fin 3 → ℝ) (hsym : ∀ k l, ∑ i, y i k * p i l = ∑ i, y i l * p i k)
    (hpsd : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, y i k * p i l) :
    (∑ i, ∑ k, (Align.dsub y p i k) ^ 2) ^ 2 / 6 ≤
      ∑ i, ∑ j, (Align.dot (y i) (y j) - Align.dot (p i) (p j)) ^ 2 ∧
    2 * (∑ i, ∑ j, Align.dot (p i) (Align.dsub y p j) ^ 2) -
      (∑ i, ∑ j, Align.dot (Align.dsub y p i) (Align.dsub y p j) ^ 2)
      ≤ ∑ i, ∑ j, (Align.dot (y i) (y j) - Align.dot (p i) (p j)) ^ 2 := by
  open Align in
  set d := dsub y p with hd
  set N : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * d i l with hN
  set T : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * p i l with hT
  set R : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, p i k * p i l with hR
  have hS : ∀ k l, ∑ i, y i k * p i l = T k l + R k l := by
    intro k l
    rw [hT, hR, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd]
    unfold dsub
    ring
  have hTs : ∀ k l, T l k = T k l := by
    intro k l
    have h1 := hsym k l
    rw [hS, hS] at h1
    have h2 : R k l = R l k := by
      rw [hR]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have s1 : ∑ i, ∑ j, dot (p i) (d j) * dot (p i) (d j) = ∑ k, ∑ l, R k l * N k l := bilin p d p d
  have s2 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (p j) = ∑ k, ∑ l, N k l * R k l := bilin d p d p
  have s3 : ∑ i, ∑ j, dot (d i) (d j) * dot (d i) (d j) = ∑ k, ∑ l, N k l * N k l := bilin d d d d
  have s4 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (p j) = ∑ k, ∑ l, T l k * T k l := by
    rw [bilin p d d p]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s5 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (d j) = ∑ k, ∑ l, T l k * N k l := by
    rw [bilin p d d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s6 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (d j) = ∑ k, ∑ l, N k l * T l k := by
    rw [bilin d p d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hL : ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
      = ∑ k, ∑ l, (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l) := by
    have e : ∀ i j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
        = dot (p i) (d j) * dot (p i) (d j) + dot (d i) (p j) * dot (d i) (p j) + dot (d i) (d j) * dot (d i) (d j)
          + 2 * (dot (p i) (d j) * dot (d i) (p j)) + 2 * (dot (p i) (d j) * dot (d i) (d j))
          + 2 * (dot (d i) (p j) * dot (d i) (d j)) := by
      intro i j
      rw [dot_sub_expand p y i j]
      ring
    simp only [e, sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2, s3, s4, s5, s6]
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    rw [hTs k l]
    ring
  have hNS : 0 ≤ ∑ k, ∑ l, N k l * (T k l + R k l) := by
    have e : ∑ k, ∑ l, N k l * (T k l + R k l) = ∑ i, ∑ k, ∑ l, d i k * d i l * ∑ j, y j k * p j l := by
      symm
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [hS, hN]
      simp only
      rw [Finset.sum_mul]
    rw [e]
    exact sum_nonneg fun i _ => hpsd (d i)
  have tr : ∑ i, ∑ k, d i k ^ 2 = N 0 0 + N 1 1 + N 2 2 := by
    simp only [Fin.sum_univ_three, hN, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hL, tr]
    have key : ∑ k, ∑ l, (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l)
        = ∑ k, ∑ l, (2 * (T k l + N k l / 2) ^ 2 + N k l ^ 2 / 2) + 2 * ∑ k, ∑ l, N k l * (T k l + R k l) := by
      simp only [Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rw [key]
    have low : ∑ k, ∑ l, (if k = l then N k l ^ 2 / 2 else 0) ≤ ∑ k, ∑ l, (2 * (T k l + N k l / 2) ^ 2 + N k l ^ 2 / 2) :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => by
        split
        · exact le_add_of_nonneg_left (by positivity)
        · positivity
    simp only [Finset.sum_ite_eq, mem_univ, if_true, Fin.sum_univ_three (f := fun k => N k k ^ 2 / 2)] at low
    nlinarith [sq_nonneg (N 0 0 - N 1 1), sq_nonneg (N 0 0 - N 2 2), sq_nonneg (N 1 1 - N 2 2)]
  · rw [hL, show (∑ i, ∑ j, dot (p i) (d j) ^ 2) = ∑ k, ∑ l, R k l * N k l from by simpa only [sq] using s1,
      show (∑ i, ∑ j, dot (d i) (d j) ^ 2) = ∑ k, ∑ l, N k l * N k l from by simpa only [sq] using s3]
    simp only [Finset.mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => by
      nlinarith only [sq_nonneg (T k l + N k l)]

/-- A04: after a suitable orthogonal map the displacement is orthogonal to the rotations, controlled by `G_X(Y)`, and not larger than
before. -/
theorem align_le {m : ℝ} {X : Config} (hx : ∀ i, ‖X i‖ = 1) (fr0 : Frame m X) {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge X (Q ∘ Y - X) ∧ mass (Q ∘ Y - X) ^ 2 / 12 ≤ gram X Y ∧
      m * mass (Q ∘ Y - X) - mass (Q ∘ Y - X) ^ 2 / 2 ≤ gram X Y ∧ mass (Q ∘ Y - X) ≤ mass (Y - X) := by
  obtain ⟨U, hU, hs, hp, hm⟩ := Align.exists_align (fun i => (Y i).ofLp) (fun i => (X i).ofLp)
  let Q := orthEquiv hU
  let Z : Config := Q ∘ Y
  have hs' : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k := hs
  have hp' : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, Z i k * X i l := hp
  have G : ∑ i, ∑ j, (⟪Z i, Z j⟫ - ⟪X i, X j⟫) ^ 2 = 2 * gram X Y := by
    rw [← gram_full hx hy]
    simp only [Z, Function.comp_apply, Q.inner_map_map]
  obtain ⟨p1, p2⟩ := procrustes (fun i => (X i).ofLp) (fun i => (Z i).ofLp) hs' hp'
  have hd : ∀ i, Align.dsub (fun i => (Z i).ofLp) (fun i => (X i).ofLp) i = ((Z - X) i).ofLp := fun _ => rfl
  simp only [hd, dot_inner, G] at p1 p2
  have e : ∑ i, ∑ k, ((Z - X) i).ofLp k ^ 2 = mass (Z - X) :=
    sum_congr rfl fun i _ => by rw [norm_sq3, Fin.sum_univ_three]
  rw [e] at p1
  have fr : m * mass (Z - X) ≤ ∑ i, ∑ j, ⟪X i, (Z - X) j⟫ ^ 2 :=
    calc
      _ = ∑ j, m * ‖(Z - X) j‖ ^ 2 := mul_sum _ _ _
      _ ≤ ∑ j, ∑ i, ⟪X i, (Z - X) j⟫ ^ 2 := sum_le_sum fun j _ => fr0 ((Z - X) j)
      _ = _ := sum_comm
  have ib := inner_sum_bound (Z - X)
  refine ⟨Q, fun k l => ?_, ?_, ?_, ?_⟩
  · show ∑ i, (Z - X) i k * X i l = ∑ i, (Z - X) i l * X i k
    simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, sum_sub_distrib, hs' k l, mul_comm (X _ k) (X _ l)]
  · change mass (Z - X) ^ 2 / 12 ≤ gram X Y
    linarith
  · change m * mass (Z - X) - mass (Z - X) ^ 2 / 2 ≤ gram X Y
    linarith
  · have key : ∀ W : Config, (∀ i, ‖W i‖ = 1) → mass (W - X) = 42 - 2 * ∑ i, ⟪X i, W i⟫ := fun W hW => by
      rw [mass, mul_sum, show (42 : ℝ) = ∑ _i : Fin 21, (2 : ℝ) by simp; norm_num, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, norm_sub_sq_real, hW, hx, real_inner_comm]; ring
    have f : ∀ W : Config, ∀ T : Matrix (Fin 3) (Fin 3) ℝ, (∀ i k, W i k = T.mulVec (Y i).ofLp k) →
        ∑ i, ⟪X i, W i⟫ = Align.alignF (fun i => (Y i).ofLp) (fun i => (X i).ofLp) T := fun W T hW => by
      unfold Align.alignF
      refine sum_congr rfl fun i _ => ?_
      rw [← dot_inner, Align.dot]
      exact sum_congr rfl fun k _ => by rw [← hW]
    change mass (Z - X) ≤ _
    rw [key Z fun i => by rw [show Z i = Q (Y i) from rfl, Q.norm_map, hy], key Y hy, f Y 1 fun i k => by rw [one_mulVec],
      f Z U fun i k => rfl]
    linarith

theorem align {m : ℝ} {X : Config} (hx : ∀ i, ‖X i‖ = 1) (fr0 : Frame m X) {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge X (Q ∘ Y - X) ∧ mass (Q ∘ Y - X) ^ 2 / 12 ≤ gram X Y ∧
      m * mass (Q ∘ Y - X) - mass (Q ∘ Y - X) ^ 2 / 2 ≤ gram X Y :=
  let ⟨Q, a, b, c, _⟩ := align_le hx fr0 hy
  ⟨Q, a, b, c⟩

/-- **Change of frame**: a configuration near `X` can be aligned to `X` without increasing the distance. -/
theorem align_near {X : Config} (hx : ∀ i, ‖X i‖ = 1) {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge X (Q ∘ Y - X) ∧ mass (Q ∘ Y - X) ≤ mass (Y - X) :=
  let ⟨Q, a, _, _, b⟩ := align_le (m := 0) hx (fun v => by rw [zero_mul]; exact sum_nonneg fun _ _ => sq_nonneg _) hy
  ⟨Q, a, b⟩

end
end T21.Ref
