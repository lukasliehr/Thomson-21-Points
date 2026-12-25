import T21.GenStars
import T21.GenBase

/-! # Closed classes and regions from the kernel facts of a certificate -/
noncomputable section
namespace T21.Cls
open Finset T21.Hull27 CaseGeometry
open T21.Face.K (Fa Pr allS allL' rawS rawL cfS cfL c40 c21 W0 rp61 top40 top61 xOK)
open T21.Face (mX bX GoodS GoodL VecP vec_of edgeOK)
open scoped Classical

/-! ### Faces -/
theorem goodS_of {D : CT} {p : Pr} {m : ℕ} {F : List ℕ} (h : mkS D F (fun l => allS p m rawS cfS c40 mX bX top40 l) = true) :
    ∀ g ∈ F.map (fS D), GoodS p m g := fun g hg => ⟨_, by rwa [mkS_eq] at h, hg⟩
theorem goodL_of {D : CT} {p : Pr} {m : ℕ} {F : List ℕ} (h : mkL D F (fun l => allL' p m rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true) :
    ∀ g ∈ F.flatMap (fL D), GoodL p m g := fun g hg => ⟨_, by rwa [mkL_eq] at h, hg⟩
theorem goodS_add {D : CT} {p : Pr} {m : ℕ} {F G : List ℕ} (h : ∀ g ∈ F.map (fS D), GoodS p m g) (k : ∀ g ∈ G.map (fS D), GoodS p m g) :
    ∀ g ∈ (F ++ G).map (fS D), GoodS p m g := fun g hg => by
  rw [List.map_append, List.mem_append] at hg; exact hg.elim (h g) (k g)
theorem goodL_add {D : CT} {p : Pr} {m : ℕ} {F G : List ℕ} (h : ∀ g ∈ F.flatMap (fL D), GoodL p m g) (k : ∀ g ∈ G.flatMap (fL D), GoodL p m g) :
    ∀ g ∈ (F ++ G).flatMap (fL D), GoodL p m g := fun g hg => by
  rw [List.flatMap_append, List.mem_append] at hg; exact hg.elim (h g) (k g)
/-- the list of the faces is complete -/
theorem full_of {D : CT} {Q F : List ℕ} (p : Q.Pairwise (· < ·)) (h : loop1 D.A Q F (fun _ => true) = true) : Full D Q F :=
  fun q0 m0 q1 m1 q2 m2 l1 l2 u => loop1_sound p h q0 m0 q1 m1 q2 m2 l1 l2 u

/-! ### Labels and vectors -/
def has (Q : List ℕ) (q : ℕ) : Bool := Q.any fun x => Nat.beq x q
theorem has_sound {Q : List ℕ} {q : ℕ} (h : has Q q = true) : q ∈ Q := by
  obtain ⟨x, m, e⟩ := List.any_eq_true.mp h
  rwa [← Nat.eq_of_beq_eq_true e]
/-- one label -/
def lab1 (w m z g B : ℕ) (Q O : List ℕ) (d a : ℕ) : Bool :=
  Nat.ble 117440512 (tb B 32 4294967295 a) ||
    (O.all (fun o => has Q (d + 4 * o + 16 * a)) && Nat.ble (2 * (m + wt w (16 * a)) * 3141593 + ((d + 4) * z + g) * 1000000) (tb B 32 4294967295 a * 1000000))
def labs (w m z g B : ℕ) (Q O : List ℕ) (d : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 => lab1 w m z g B Q O d a && labs w m z g B Q O d a
theorem labs_sound {w m z g B : ℕ} {Q O : List ℕ} {d : ℕ} : ∀ {n : ℕ}, labs w m z g B Q O d n = true → ∀ a < n, tb B 32 4294967295 a < 7 * 2 ^ 24 →
    (∀ o ∈ O, d + 4 * o + 16 * a ∈ Q) ∧ 2 * (m + wt w (16 * a)) * 3141593 + ((d + 4) * z + g) * 1000000 ≤ tb B 32 4294967295 a * 1000000
  | 0, _, a, ha, _ => absurd ha (by omega)
  | n + 1, h, a, ha, lt => by
    rw [labs, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · exact labs_sound h.2 a ha lt
    · have h := h.1
      rw [lab1, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · have := Nat.le_of_ble_eq_true h; omega
      · exact ⟨fun o ho => has_sound (List.all_eq_true.mp h1 o ho), Nat.le_of_ble_eq_true h2⟩
/-- the vectors of the sides -/
def vecs (X b : ℕ) (O : List ℕ) : Bool :=
  xOK mX bX b && O.all fun c => O.all fun o => xOK mX bX (vx X (c + 4 * o)) && edgeOK b (vx X (c + 4 * o)) (vx X (o + 4 * c))
theorem vecs_sound {X b : ℕ} {O : List ℕ} (h : vecs X b O = true) : VecP b ∧ (∀ c ∈ O, ∀ o ∈ O, VecP (vx X (c + 4 * o))) ∧
    ∀ c ∈ O, ∀ o ∈ O, edgeOK b (vx X (c + 4 * o)) (vx X (o + 4 * c)) = true := by
  rw [vecs, Bool.and_eq_true] at h
  have k c hc o ho := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp (List.all_eq_true.mp h.2 c hc) o ho :)
  exact ⟨vec_of h.1, fun c hc o ho => vec_of (k c hc o ho).1, fun c hc o ho => (k c hc o ho).2⟩

/-! ### Counting vertices -/
theorem cn_sum (T : Atlas) (small : ∀ v, dc T v < 4) (F : ℕ → ℤ) : ∑ v, F (dc T v) = cn T 0 * F 0 + cn T 1 * F 1 + cn T 2 * F 2 + cn T 3 * F 3 := by
  have := (sum_fiberwise_of_maps_to (s := univ) (t := range 4) (g := dc T) (fun v _ => mem_range.mpr (small v)) fun v => F (dc T v)).symm
  rw [this]
  have one d : ∑ v ∈ univ.filter (fun v => dc T v = d), F (dc T v) = cn T d * F d := by
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul, cn]
  simp only [one, sum_range_succ, range_zero, sum_empty, zero_add]
/-- numbers of the vertices of degree 5 and 6 -/
theorem cn_euler {T : Atlas} (r : T.Regular) (small : ∀ v, dc T v < 4) (h : ∑ v, (T.nbr v).card = 114) :
    cn T 1 + 2 * cn T 0 = 12 + cn T 3 ∧ cn T 2 + 2 * cn T 3 = 9 + cn T 0 := by
  have a := cn_sum T small fun _ => 1
  have b := cn_sum T small fun d => d + 4
  have c : ∑ v, ((dc T v : ℤ) + 4) = 114 := by
    rw [← show ((114 : ℕ) : ℤ) = 114 from rfl, ← h, Nat.cast_sum]
    exact sum_congr rfl fun v _ => by rw [deg_eq r v]; push_cast; rfl
  rw [c] at b
  have d : ∑ _v : Label, (1 : ℤ) = 21 := by simp
  rw [d] at a
  push_cast at a b
  omega

/-! ### The conclusion -/
/-- No minimizer with all degrees at most 7 has `x` vertices of degree 4 and `y` of degree 7 with `P x y`. -/
def Shut (P : ℕ → ℕ → Prop) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → ¬ P (cn A.atlas 0) (cn A.atlas 3)
/-- sum of the gains with `x` vertices of degree 4 and `y` of degree 7 -/
def gain (g : ℕ → ℕ) (x y : ℕ) : ℤ := 12 * g 5 + 9 * g 6 + x * (g 4 - 2 * g 5 + g 6) + y * (g 5 - 2 * g 6 + g 7)
/-- `2^30 10^6` times the budget -/
def CD.R (C : CD) : ℤ := 2 ^ 51 * 167641623 - (441 * C.H.getD 0 0 - 21 * Face.K.sum C.H) * (2 ^ 24 * 1000000) - 38 * (2 ^ 63 - C.D.K) * 1000000
  + 38 * 384 * 2 ^ 50 * 1000000 - 114 * C.z * (2 ^ 30 * 1000000)
/-- `U = 167.6416224` is rounded up to `167.641623` -/
theorem CD.R_ge (C : CD) : 2 ^ 30 * 1000000 * (2 ^ 20 * (2 * U - Face.e0 C.H - 38 * C.c) - 114 * C.z) ≤ (C.R : ℝ) := by
  unfold CD.R U Face.e0 CD.c; push_cast; nlinarith

/-- what the kernel facts have to say about the numbers of vertices: `n` bounds the numbers of the degrees, the gain is at least `G` -/
def Range (P : ℕ → ℕ → Prop) (n g : ℕ → ℕ) (G : ℤ) : Prop :=
  ∀ x y n5 n6, P x y → n5 + 2 * x = 12 + y → n6 + 2 * y = 9 + x → x ≤ n 0 ∧ n5 ≤ n 1 ∧ n6 ≤ n 2 ∧ y ≤ n 3 ∧ G ≤ gain g x y

theorem facts (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7) :
    A.atlas.Regular ∧ A.atlas.Pure ∧ A.atlas.Sphere ∧ (∀ v, dc A.atlas v < 4) ∧
      cn A.atlas 1 + 2 * cn A.atlas 0 = 12 + cn A.atlas 3 ∧ cn A.atlas 2 + 2 * cn A.atlas 3 = 9 + cn A.atlas 0 := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have cnt := A.sphere_counts hY.1 hh cap fac deg
  have small v : dc A.atlas v < 4 := by have := h7 v; unfold dc; omega
  exact ⟨r, A.pure_atlas hY.1 hh cap fac, cnt.1, small, cn_euler r small cnt.2⟩

/-- **A class or a region is impossible**, from the kernel facts. -/
theorem shut_of (h07 : Known) {C : CD} {O : List ℕ} {n K : ℕ → ℕ} {P : ℕ → ℕ → Prop} {G : ℤ} (ok : C.OK O) (W : WordsOK n O C.D C.Lb C.B C.V C.u K)
    (hO : ∀ d < 4, d ∈ O ∨ n d = 0) (hP : Range P n C.g G) (neg : C.R ≤ G * (2 ^ 30 * 1000000)) : Shut P := by
  intro Y hY A h7 p
  obtain ⟨r, pure, -, small, e1, e2⟩ := facts h07 hY A h7
  obtain ⟨a0, a1, a2, a3, a4⟩ := hP _ _ _ _ p e1 e2
  have caps : Caps A.atlas n := ⟨small, fun d hd => by
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption⟩
  have mem := caps.mem hO
  refine class_closed h07.s07 h07.s11 h07.s15 h07.s16 h07.s19 h07.s23 h07.s24a h07.s24c hY A ok mem (W.stars r caps mem) ?_
  have s : ∑ v, (C.g (A.atlas.nbr v).card : ℤ) = gain C.g (cn A.atlas 0) (cn A.atlas 3) := by
    have := cn_sum A.atlas small fun d => C.g (d + 4)
    rw [sum_congr rfl fun v _ => by rw [deg_eq r v]]
    rw [this, gain]
    have e1 : (cn A.atlas 1 : ℤ) = 12 + cn A.atlas 3 - 2 * cn A.atlas 0 := by omega
    have e2 : (cn A.atlas 2 : ℤ) = 9 + cn A.atlas 0 - 2 * cn A.atlas 3 := by omega
    rw [e1, e2]; ring
  have s' : ∑ v, (C.g (A.atlas.nbr v).card : ℝ) = ((gain C.g (cn A.atlas 0) (cn A.atlas 3) : ℤ) : ℝ) := by rw [← s]; push_cast; rfl
  rw [s']
  have l : (C.R : ℝ) ≤ ((gain C.g (cn A.atlas 0) (cn A.atlas 3) : ℤ) : ℝ) * (2 ^ 30 * 1000000) := by
    have := neg.trans (mul_le_mul_of_nonneg_right a4 (by norm_num)); exact_mod_cast this
  replace l := C.R_ge.trans l
  nlinarith
end T21.Cls
#print axioms T21.Cls.shut_of
