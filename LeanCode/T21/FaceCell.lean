import T21.FaceAngle

/-! # Interpolation on a cell of the node grid

`lerp3 p q r V i j k` is the trilinear interpolation of the node values `V` at the eight corners of the
cell with least corner `(i, j, k)`. A function with bounded second derivatives lies above the
interpolation of suitably lowered values. -/
noncomputable section
namespace T21.Face
open Real CaseGeometry

def lerp (p a b : ℝ) : ℝ := (1 - p) * a + p * b
def lerp3 (p q r : ℝ) (V : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ :=
  lerp p (lerp q (lerp r (V i j k) (V i j (k+1))) (lerp r (V i (j+1) k) (V i (j+1) (k+1))))
    (lerp q (lerp r (V (i+1) j k) (V (i+1) j (k+1))) (lerp r (V (i+1) (j+1) k) (V (i+1) (j+1) (k+1))))

abbrev I01 := Set.Icc (0 : ℝ) 1

theorem lerp_mono {p a b c d : ℝ} (hp : p ∈ I01) (h1 : a ≤ c) (h2 : b ≤ d) : lerp p a b ≤ lerp p c d :=
  add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2)) (mul_le_mul_of_nonneg_left h2 hp.1)
theorem lerp_same (p a : ℝ) : lerp p a a = a := by unfold lerp; ring
theorem lerp_ge {p a b m : ℝ} (hp : p ∈ I01) (h1 : m ≤ a) (h2 : m ≤ b) : m ≤ lerp p a b := by
  rw [← lerp_same p m]; exact lerp_mono hp h1 h2

/-- The eight corners of a cell. -/
def Corners (i j k : ℕ) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) → (c = k ∨ c = k + 1) → P a b c

theorem lerp3_mono {p q r : ℝ} (hp : p ∈ I01) (hq : q ∈ I01) (hr : r ∈ I01) {V W : ℕ → ℕ → ℕ → ℝ} {i j k : ℕ}
    (h : Corners i j k fun a b c => V a b c ≤ W a b c) : lerp3 p q r V i j k ≤ lerp3 p q r W i j k := by
  have z : ∀ n : ℕ, n = n ∨ n = n + 1 := fun n => .inl rfl
  have o : ∀ n : ℕ, n + 1 = n ∨ n + 1 = n + 1 := fun n => .inr rfl
  exact lerp_mono hp
    (lerp_mono hq (lerp_mono hr (h _ _ _ (z _) (z _) (z _)) (h _ _ _ (z _) (z _) (o _)))
      (lerp_mono hr (h _ _ _ (z _) (o _) (z _)) (h _ _ _ (z _) (o _) (o _))))
    (lerp_mono hq (lerp_mono hr (h _ _ _ (o _) (z _) (z _)) (h _ _ _ (o _) (z _) (o _)))
      (lerp_mono hr (h _ _ _ (o _) (o _) (z _)) (h _ _ _ (o _) (o _) (o _))))

theorem lerp3_const (p q r m : ℝ) (i j k : ℕ) : lerp3 p q r (fun _ _ _ => m) i j k = m := by
  simp only [lerp3, lerp_same]
theorem lerp3_ge {p q r m : ℝ} (hp : p ∈ I01) (hq : q ∈ I01) (hr : r ∈ I01) {V : ℕ → ℕ → ℕ → ℝ} {i j k : ℕ}
    (h : Corners i j k fun a b c => m ≤ V a b c) : m ≤ lerp3 p q r V i j k := by
  rw [← lerp3_const p q r m i j k]; exact lerp3_mono hp hq hr h
theorem lerp3_add (p q r : ℝ) (V W : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r (fun a b c => V a b c + W a b c) i j k = lerp3 p q r V i j k + lerp3 p q r W i j k := by
  simp only [lerp3, lerp]; ring
theorem lerp3_mul (p q r s : ℝ) (V : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r (fun a b c => s * V a b c) i j k = s * lerp3 p q r V i j k := by
  simp only [lerp3, lerp]; ring
theorem lerp3_fst (p q r : ℝ) (v : ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r (fun a _ _ => v a) i j k = lerp p (v i) (v (i+1)) := by simp only [lerp3, lerp_same]
theorem lerp3_snd (p q r : ℝ) (v : ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r (fun _ b _ => v b) i j k = lerp q (v j) (v (j+1)) := by simp only [lerp3, lerp_same]
theorem lerp3_trd (p q r : ℝ) (v : ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r (fun _ _ c => v c) i j k = lerp r (v k) (v (k+1)) := by simp only [lerp3, lerp_same]
theorem lerp3_swap12 (p q r : ℝ) (V : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r V i j k = lerp3 q p r (fun b a c => V a b c) j i k := by simp only [lerp3, lerp]; ring
theorem lerp3_rot (p q r : ℝ) (V : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) :
    lerp3 p q r V i j k = lerp3 r p q (fun c a b => V a b c) k i j := by simp only [lerp3, lerp]; ring

/-- Position of `t` in `[a, b]` and the bump `(t - a)(b - t)/2`. -/
def pos (a b t : ℝ) : ℝ := (t - a) / (b - a)
def bump (a b t : ℝ) : ℝ := (t - a) * (b - t) / 2

theorem pos_mem {a b t : ℝ} (h : a < b) (ht : t ∈ Set.Icc a b) : pos a b t ∈ I01 := by
  have d := sub_pos.mpr h
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) d.le, (div_le_one d).mpr (sub_le_sub_right ht.2 a)⟩
theorem bump_nonneg {a b t : ℝ} (ht : t ∈ Set.Icc a b) : 0 ≤ bump a b t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) (by norm_num)
theorem bump_le (a b t : ℝ) : bump a b t ≤ (b - a) ^ 2 / 8 := by
  unfold bump; nlinarith [sq_nonneg (2 * t - a - b)]
theorem pos_eq {a b t : ℝ} (h : a < b) : 1 - pos a b t = (b - t) / (b - a) := by
  have d := (sub_pos.mpr h).ne'
  unfold pos; field_simp; ring
theorem pos_point {a b : ℝ} (h : a < b) (t : ℝ) : lerp (pos a b t) a b = t := by
  have d := (sub_pos.mpr h).ne'
  unfold lerp pos; field_simp; ring

/-- `f` has an upper bound `C` for its second derivative on `[a, b]`, in the form that is used. -/
def Curved (f : ℝ → ℝ) (a b C : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, lerp (pos a b t) (f a) (f b) - C * bump a b t ≤ f t

theorem curved_of_deriv {f f1 f2 : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (h1 : ∀ s ∈ Set.Icc a b, HasDerivAt f (f1 s) s) (h2 : ∀ s ∈ Set.Icc a b, HasDerivAt f1 (f2 s) s)
    (hC : ∀ s ∈ Set.Icc a b, f2 s ≤ C) : Curved f a b C := fun t ht => by
  have := interp hab h1 h2 hC ht
  rw [lerp, pos_eq hab]; exact this

/-- Three directions, one after the other. -/
theorem curved3 {f : ℝ → ℝ → ℝ → ℝ} {X Y Z : ℕ → ℝ} {i j k : ℕ} {A B C x y z : ℝ}
    (hx : x ∈ Set.Icc (X i) (X (i+1))) (hy : y ∈ Set.Icc (Y j) (Y (j+1))) (hz : z ∈ Set.Icc (Z k) (Z (k+1)))
    (lx : X i < X (i+1)) (ly : Y j < Y (j+1))
    (h1 : ∀ y ∈ Set.Icc (Y j) (Y (j+1)), ∀ z ∈ Set.Icc (Z k) (Z (k+1)), Curved (fun x => f x y z) (X i) (X (i+1)) A)
    (h2 : ∀ x ∈ Set.Icc (X i) (X (i+1)), ∀ z ∈ Set.Icc (Z k) (Z (k+1)), Curved (fun y => f x y z) (Y j) (Y (j+1)) B)
    (h3 : ∀ x ∈ Set.Icc (X i) (X (i+1)), ∀ y ∈ Set.Icc (Y j) (Y (j+1)), Curved (fun z => f x y z) (Z k) (Z (k+1)) C) :
    lerp3 (pos (X i) (X (i+1)) x) (pos (Y j) (Y (j+1)) y) (pos (Z k) (Z (k+1)) z)
        (fun a b c => f (X a) (Y b) (Z c)) i j k
      - A * bump (X i) (X (i+1)) x - B * bump (Y j) (Y (j+1)) y - C * bump (Z k) (Z (k+1)) z ≤ f x y z := by
  have px := pos_mem lx hx
  have py := pos_mem ly hy
  have x0 := Set.left_mem_Icc.mpr lx.le
  have x1 := Set.right_mem_Icc.mpr lx.le
  have y0 := Set.left_mem_Icc.mpr ly.le
  have y1 := Set.right_mem_Icc.mpr ly.le
  have inner (a : ℝ) (ha : a ∈ Set.Icc (X i) (X (i+1))) :
      lerp (pos (Y j) (Y (j+1)) y) (lerp (pos (Z k) (Z (k+1)) z) (f a (Y j) (Z k)) (f a (Y j) (Z (k+1))))
        (lerp (pos (Z k) (Z (k+1)) z) (f a (Y (j+1)) (Z k)) (f a (Y (j+1)) (Z (k+1))))
        - B * bump (Y j) (Y (j+1)) y - C * bump (Z k) (Z (k+1)) z ≤ f a y z := by
    have e0 := h3 a ha _ y0 z hz
    have e1 := h3 a ha _ y1 z hz
    have e2 := h2 a ha z hz y hy
    have m := lerp_mono py e0 e1
    simp only [lerp] at *
    linarith
  have m := lerp_mono px (inner _ x0) (inner _ x1)
  have e := h1 y hy z hz x hx
  simp only [lerp3, lerp] at *
  linarith

/-- The lowered values at the corners may use a different bound of the second derivative at every corner. -/
theorem lowered3 {f : ℝ → ℝ → ℝ → ℝ} {X Y Z : ℕ → ℝ} {i j k : ℕ} {x y z : ℝ}
    (hx : x ∈ Set.Icc (X i) (X (i+1))) (hy : y ∈ Set.Icc (Y j) (Y (j+1))) (hz : z ∈ Set.Icc (Z k) (Z (k+1)))
    (lx : X i < X (i+1)) (ly : Y j < Y (j+1)) (lz : Z k < Z (k+1)) {A B C : ℕ → ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℕ → ℝ}
    (h1 : Corners i j k fun a b c => ∀ y ∈ Set.Icc (Y j) (Y (j+1)), ∀ z ∈ Set.Icc (Z k) (Z (k+1)),
      Curved (fun x => f x y z) (X i) (X (i+1)) (A a b c))
    (h2 : Corners i j k fun a b c => ∀ x ∈ Set.Icc (X i) (X (i+1)), ∀ z ∈ Set.Icc (Z k) (Z (k+1)),
      Curved (fun y => f x y z) (Y j) (Y (j+1)) (B a b c))
    (h3 : Corners i j k fun a b c => ∀ x ∈ Set.Icc (X i) (X (i+1)), ∀ y ∈ Set.Icc (Y j) (Y (j+1)),
      Curved (fun z => f x y z) (Z k) (Z (k+1)) (C a b c))
    (h0 : Corners i j k fun a b c => 0 ≤ A a b c ∧ 0 ≤ B a b c ∧ 0 ≤ C a b c)
    (hV : Corners i j k fun a b c => V a b c ≤ f (X a) (Y b) (Z c) - A a b c * ((X (i+1) - X i) ^ 2 / 8)
      - B a b c * ((Y (j+1) - Y j) ^ 2 / 8) - C a b c * ((Z (k+1) - Z k) ^ 2 / 8)) :
    lerp3 (pos (X i) (X (i+1)) x) (pos (Y j) (Y (j+1)) y) (pos (Z k) (Z (k+1)) z) V i j k ≤ f x y z := by
  let S : Finset (ℕ × ℕ × ℕ) := ({i, i+1} : Finset ℕ) ×ˢ (({j, j+1} : Finset ℕ) ×ˢ ({k, k+1} : Finset ℕ))
  have ne : S.Nonempty := ⟨(i, j, k), by simp [S]⟩
  have mem {a b c : ℕ} : (a, b, c) ∈ S ↔ (a = i ∨ a = i+1) ∧ (b = j ∨ b = j+1) ∧ (c = k ∨ c = k+1) := by simp [S]
  obtain ⟨⟨a1, b1, c1⟩, m1, l1⟩ := S.exists_min_image (fun s => A s.1 s.2.1 s.2.2) ne
  obtain ⟨⟨a2, b2, c2⟩, m2, l2⟩ := S.exists_min_image (fun s => B s.1 s.2.1 s.2.2) ne
  obtain ⟨⟨a3, b3, c3⟩, m3, l3⟩ := S.exists_min_image (fun s => C s.1 s.2.1 s.2.2) ne
  have n1 := mem.mp m1
  have n2 := mem.mp m2
  have n3 := mem.mp m3
  have g := curved3 (f := f) hx hy hz lx ly (h1 _ _ _ n1.1 n1.2.1 n1.2.2)
    (h2 _ _ _ n2.1 n2.2.1 n2.2.2) (h3 _ _ _ n3.1 n3.2.1 n3.2.2)
  have p1 := (h0 _ _ _ n1.1 n1.2.1 n1.2.2).1
  have p2 := (h0 _ _ _ n2.1 n2.2.1 n2.2.2).2.1
  have p3 := (h0 _ _ _ n3.1 n3.2.1 n3.2.2).2.2
  have b1' := mul_le_mul_of_nonneg_left (bump_le (X i) (X (i+1)) x) p1
  have b2' := mul_le_mul_of_nonneg_left (bump_le (Y j) (Y (j+1)) y) p2
  have b3' := mul_le_mul_of_nonneg_left (bump_le (Z k) (Z (k+1)) z) p3
  have mono := lerp3_mono (pos_mem lx hx) (pos_mem ly hy) (pos_mem lz hz) (V := V) (i := i) (j := j) (k := k)
    (W := fun a b c => f (X a) (Y b) (Z c) + -(A a1 b1 c1 * ((X (i+1) - X i) ^ 2 / 8)
      + B a2 b2 c2 * ((Y (j+1) - Y j) ^ 2 / 8) + C a3 b3 c3 * ((Z (k+1) - Z k) ^ 2 / 8))) (fun a b c ha hb hc => by
      have v := hV a b c ha hb hc
      have s : (a, b, c) ∈ S := mem.mpr ⟨ha, hb, hc⟩
      have q1 := mul_le_mul_of_nonneg_right (l1 _ s) (by positivity : 0 ≤ (X (i+1) - X i) ^ 2 / 8)
      have q2 := mul_le_mul_of_nonneg_right (l2 _ s) (by positivity : 0 ≤ (Y (j+1) - Y j) ^ 2 / 8)
      have q3 := mul_le_mul_of_nonneg_right (l3 _ s) (by positivity : 0 ≤ (Z (k+1) - Z k) ^ 2 / 8)
      simp only at v q1 q2 q3 ⊢; linarith)
  rw [lerp3_add, lerp3_const] at mono
  linarith

end T21.Face
#print axioms T21.Face.lowered3
