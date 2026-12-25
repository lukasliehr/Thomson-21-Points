import T21.RefKind
namespace T21.Ref.Cert
open Finset
open scoped RealInnerProductSpace
def frameDot (a b : V3 ℤ) := a.x*b.x+a.y*b.y+a.z*b.z
def FrameDominates (D : Dat) (m : Nat) (p q r : V3 ℤ) : Prop :=
  let l := Int.ofNat (m * 295147905179352825856 + 72057594037927936)
  (l + 1000 * (az (mom D V3.x V3.y - frameDot p q) + az (mom D V3.x V3.z - frameDot p r)) ≤ 1000 * (mom D V3.x V3.x - frameDot p p)) ∧
  (l + 1000 * (az (mom D V3.x V3.y - frameDot p q) + az (mom D V3.y V3.z - frameDot q r)) ≤ 1000 * (mom D V3.y V3.y - frameDot q q)) ∧
  (l + 1000 * (az (mom D V3.x V3.z - frameDot p r) + az (mom D V3.y V3.z - frameDot q r)) ≤ 1000 * (mom D V3.z V3.z - frameDot r r))
theorem root_frame {D : Dat} {m : ℕ} (p q r : V3 ℤ) (hu : ∀ i : Fin 21, unitOk D i = true) (h : FrameDominates D m p q r) : Frame (m / 1000) (tabC D) := by
  have hX : ∀ i, ‖tabC D i‖ = 1 := fun i => tab_unit (hu i)
  have cx := fun i => (tab_close (hu i)).1
  have cy := fun i => (tab_close (hu i)).2.1
  have cz := fun i => (tab_close (hu i)).2.2
  let dot := frameDot
  have corr (x y : V3 ℤ) (v : ℝ) (M : ℤ) (H : |2 ^ 68 * v - M| ≤ 21 * 2 ^ 36) :
      |2 ^ 68 * (v - (dot x y : ℝ) / 2^68) - ((M - dot x y : ℤ) : ℝ)| ≤ 21 * 2 ^ 36 := by
    push_cast; convert H using 2 <;> ring
  have xx := (abs_le.mp (corr p p _ _ (mom_near hX (f := V3.x) (g := V3.x) (k := 0) (l := 0) cx cx))).1
  have yy := (abs_le.mp (corr q q _ _ (mom_near hX (f := V3.y) (g := V3.y) (k := 1) (l := 1) cy cy))).1
  have zz := (abs_le.mp (corr r r _ _ (mom_near hX (f := V3.z) (g := V3.z) (k := 2) (l := 2) cz cz))).1
  have xy := corr p q _ _ (mom_near hX (f := V3.x) (g := V3.y) (k := 0) (l := 1) cx cy)
  have xz := corr p r _ _ (mom_near hX (f := V3.x) (g := V3.z) (k := 0) (l := 2) cx cz)
  have yz := corr q r _ _ (mom_near hX (f := V3.y) (g := V3.z) (k := 1) (l := 2) cy cz)
  unfold FrameDominates at h
  obtain ⟨h1, h2, h3⟩ := h
  have cast : ∀ a b c : ℤ, Int.add (Int.ofNat (Nat.add (Nat.mul m 295147905179352825856) 72057594037927936))
      (Int.mul 1000 (Int.add (az a) (az b))) ≤ Int.mul 1000 c → (m : ℝ) * 2 ^ 68 + 2 ^ 56 + 1000 * (|(a : ℝ)| + |(b : ℝ)|) ≤ 1000 * c := by
    intro a b c h
    have h : ((m * 295147905179352825856 + 72057594037927936 : ℕ) : ℤ) + 1000 * (az a + az b) ≤ 1000 * c := h
    have h : ((((m * 295147905179352825856 + 72057594037927936 : ℕ) : ℤ) + 1000 * (az a + az b) : ℤ) : ℝ) ≤ ((1000 * c : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h
    rw [az_cast, az_cast] at h
    norm_num at h ⊢
    exact h
  have h1 := cast _ _ _ h1
  have h2 := cast _ _ _ h2
  have h3 := cast _ _ _ h3
  have ab : ∀ {x y : ℝ}, |2 ^ 68 * x - y| ≤ 21 * 2 ^ 36 → 2 ^ 68 * |x| ≤ |y| + 21 * 2 ^ 36 := by
    intro x y h
    have := abs_sub_abs_le_abs_sub (2 ^ 68 * x) y
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 68)] at this
    linarith
  have xy := ab xy
  have xz := ab xz
  have yz := ab yz
  intro v
  have e : ∑ i, ⟪tabC D i, v⟫ ^ 2 = (∑ i, tabC D i 0 * tabC D i 0) * v 0 ^ 2 + (∑ i, tabC D i 1 * tabC D i 1) * v 1 ^ 2 +
      (∑ i, tabC D i 2 * tabC D i 2) * v 2 ^ 2 + 2 * ((∑ i, tabC D i 0 * tabC D i 1) * (v 0 * v 1) +
      (∑ i, tabC D i 0 * tabC D i 2) * (v 0 * v 2) + (∑ i, tabC D i 1 * tabC D i 2) * (v 1 * v 2)) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [inner_xyz]; ring
  have low : (∑ i, ⟪tabC D i, v⟫ ^ 2) ≥
    ((∑ i, tabC D i 0 * tabC D i 0) - (dot p p : ℝ)/2^68) * v 0 ^ 2 +
    ((∑ i, tabC D i 1 * tabC D i 1) - (dot q q : ℝ)/2^68) * v 1 ^ 2 +
    ((∑ i, tabC D i 2 * tabC D i 2) - (dot r r : ℝ)/2^68) * v 2 ^ 2 +
    2 * (((∑ i, tabC D i 0 * tabC D i 1) - (dot p q : ℝ)/2^68) * (v 0*v 1) +
    ((∑ i, tabC D i 0 * tabC D i 2) - (dot p r : ℝ)/2^68) * (v 0*v 2) +
    ((∑ i, tabC D i 1 * tabC D i 2) - (dot q r : ℝ)/2^68) * (v 1*v 2)) := by
    rw [e]
    dsimp [dot, frameDot]; push_cast
    linarith only [sq_nonneg ((p.x:ℝ)*v 0+q.x*v 1+r.x*v 2),
      sq_nonneg ((p.y:ℝ)*v 0+q.y*v 1+r.y*v 2), sq_nonneg ((p.z:ℝ)*v 0+q.z*v 1+r.z*v 2)]
  refine le_trans ?_ low
  rw [norm_xyz]
  generalize ((∑ i, tabC D i 0 * tabC D i 0) - (dot p p : ℝ) / 2^68) = X0 at *
  generalize ((∑ i, tabC D i 1 * tabC D i 1) - (dot q q : ℝ) / 2^68) = X1 at *
  generalize ((∑ i, tabC D i 2 * tabC D i 2) - (dot r r : ℝ) / 2^68) = X2 at *
  generalize ((∑ i, tabC D i 0 * tabC D i 1) - (dot p q : ℝ) / 2^68) = Y0 at *
  generalize ((∑ i, tabC D i 0 * tabC D i 2) - (dot p r : ℝ) / 2^68) = Y1 at *
  generalize ((∑ i, tabC D i 1 * tabC D i 2) - (dot q r : ℝ) / 2^68) = Y2 at *
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 2 = c at *
  have t : ∀ Y s t : ℝ, -(|Y| * (s ^ 2 + t ^ 2)) ≤ 2 * (Y * (s * t)) := by
    intro Y s t
    have a1 : |2 * (Y * (s * t))| ≤ |Y| * (s ^ 2 + t ^ 2) := by
      rw [show 2 * (Y * (s * t)) = Y * (2 * (s * t)) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
    exact (abs_le.mp a1).1
  have t1 := t Y0 a b
  have t2 := t Y1 a c
  have t3 := t Y2 b c
  have d1 : (m : ℝ) / 1000 + |Y0| + |Y1| ≤ X0 := by norm_num at *; linarith
  have d2 : (m : ℝ) / 1000 + |Y0| + |Y2| ≤ X1 := by norm_num at *; linarith
  have d3 : (m : ℝ) / 1000 + |Y1| + |Y2| ≤ X2 := by norm_num at *; linarith
  have m1 := mul_le_mul_of_nonneg_right d1 (sq_nonneg a)
  have m2 := mul_le_mul_of_nonneg_right d2 (sq_nonneg b)
  have m3 := mul_le_mul_of_nonneg_right d3 (sq_nonneg c)
  linarith

end T21.Ref.Cert
