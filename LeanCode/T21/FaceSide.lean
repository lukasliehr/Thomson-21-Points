import T21.FaceGrid

/-! # Interpolation bounds that can be added: `c` is the coefficient of the bump that is still to be paid -/
noncomputable section
namespace T21.Face
open Real CaseGeometry

/-! ### One variable -/
/-- `f ≥` the interpolation of `v` minus `c` times the bump on interval `i` of the axis. -/
def One (L : List K.Nd) (i : ℕ) (f : ℝ → ℝ) (v : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (pt L i) (pt L (i+1)), lerp (pos (pt L i) (pt L (i+1)) t) (v i) (v (i+1)) - c * bump (pt L i) (pt L (i+1)) t ≤ f t

section one
variable {L : List K.Nd} {i : ℕ} {f g : ℝ → ℝ} {v w : ℕ → ℝ} {c d : ℝ}
theorem One.of_curved (h : Curved f (pt L i) (pt L (i+1)) c) : One L i f (fun a => f (pt L a)) c := h
theorem One.add (h : One L i f v c) (k : One L i g w d) : One L i (fun t => f t + g t) (fun a => v a + w a) (c + d) := fun t ht => by
  have h1 := h t ht
  have h2 := k t ht
  simp only [lerp] at *; linarith
theorem One.smul {s : ℝ} (hs : 0 ≤ s) (h : One L i f v c) : One L i (fun t => s * f t) (fun a => s * v a) (s * c) := fun t ht => by
  have h1 := mul_le_mul_of_nonneg_left (h t ht) hs
  simp only [lerp] at *; linarith
theorem One.congr (h : One L i f v c) (e : ∀ t ∈ Set.Icc (pt L i) (pt L (i+1)), f t = g t) : One L i g v c := fun t ht => by
  rw [← e t ht]; exact h t ht
theorem One.mono (A : Axis L) (hi : i + 1 < L.length) (h : One L i f v c) (hc : c ≤ d) (h0 : w i ≤ v i) (h1 : w (i+1) ≤ v (i+1)) :
    One L i f w d := fun t ht => by
  refine le_trans (sub_le_sub (lerp_mono (pos_mem (pt_lt A hi) ht) h0 h1) (mul_le_mul_of_nonneg_right hc (bump_nonneg ht))) (h t ht)
theorem One.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {V : ι → ℕ → ℝ} {C : ι → ℝ} (h : ∀ a ∈ s, One L i (F a) (V a) (C a)) :
    One L i (fun t => ∑ a ∈ s, F a t) (fun n => ∑ a ∈ s, V a n) (∑ a ∈ s, C a) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t _; simp [lerp]
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using this
end one

/-! ### Three variables -/
/-- As `One`, on the cell `i j k`, with one coefficient for every direction. -/
def Tri (L1 L2 L3 : List K.Nd) (i j k : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (V : ℕ → ℕ → ℕ → ℝ) (A B C : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)),
    lerp3 (pos (pt L1 i) (pt L1 (i+1)) x) (pos (pt L2 j) (pt L2 (j+1)) y) (pos (pt L3 k) (pt L3 (k+1)) z) V i j k
      - A * bump (pt L1 i) (pt L1 (i+1)) x - B * bump (pt L2 j) (pt L2 (j+1)) y - C * bump (pt L3 k) (pt L3 (k+1)) z ≤ f x y z

section tri
variable {L1 L2 L3 : List K.Nd} {i j k : ℕ} {f g : ℝ → ℝ → ℝ → ℝ} {V W : ℕ → ℕ → ℕ → ℝ} {A B C A' B' C' : ℝ}
theorem Tri.add (h : Tri L1 L2 L3 i j k f V A B C) (h' : Tri L1 L2 L3 i j k g W A' B' C') :
    Tri L1 L2 L3 i j k (fun x y z => f x y z + g x y z) (fun a b c => V a b c + W a b c) (A + A') (B + B') (C + C') :=
  fun x hx y hy z hz => by
    have h1 := h x hx y hy z hz
    have h2 := h' x hx y hy z hz
    rw [lerp3_add]; linarith
theorem Tri.smul {s : ℝ} (hs : 0 ≤ s) (h : Tri L1 L2 L3 i j k f V A B C) :
    Tri L1 L2 L3 i j k (fun x y z => s * f x y z) (fun a b c => s * V a b c) (s * A) (s * B) (s * C) :=
  fun x hx y hy z hz => by
    have h1 := mul_le_mul_of_nonneg_left (h x hx y hy z hz) hs
    rw [lerp3_mul]; linarith
theorem Tri.fst {u : ℝ → ℝ} {v : ℕ → ℝ} {c : ℝ} (h : One L1 i u v c) : Tri L1 L2 L3 i j k (fun x _ _ => u x) (fun a _ _ => v a) c 0 0 :=
  fun x hx y _ z _ => by rw [lerp3_fst]; have := h x hx; linarith
theorem Tri.snd {u : ℝ → ℝ} {v : ℕ → ℝ} {c : ℝ} (h : One L2 j u v c) : Tri L1 L2 L3 i j k (fun _ y _ => u y) (fun _ b _ => v b) 0 c 0 :=
  fun x _ y hy z _ => by rw [lerp3_snd]; have := h y hy; linarith
theorem Tri.trd {u : ℝ → ℝ} {v : ℕ → ℝ} {c : ℝ} (h : One L3 k u v c) : Tri L1 L2 L3 i j k (fun _ _ z => u z) (fun _ _ c => v c) 0 0 c :=
  fun x _ y _ z hz => by rw [lerp3_trd]; have := h z hz; linarith

/-- The three angles and their sum. `e a` is the credit of node `a`. -/
theorem Tri.pay (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length)
    {c1 c2 c3 m ν1 ν2 ν3 E1 E2 E3 M1 M2 M3 : ℝ} {T : ℝ}
    (h : Tri L1 L2 L3 i j k f V (c1 - m * ν1) (c2 - m * ν2) (c3 - m * ν3))
    (e1 : E1 ≤ ν1 * ((pt L1 (i+1) - pt L1 i) ^ 2 / 8)) (e2 : E2 ≤ ν2 * ((pt L2 (j+1) - pt L2 j) ^ 2 / 8))
    (e3 : E3 ≤ ν3 * ((pt L3 (k+1) - pt L3 k) ^ 2 / 8)) (hm : 0 ≤ m)
    (m1 : c1 * ((pt L1 (i+1) - pt L1 i) ^ 2 / 8) ≤ M1) (m2 : c2 * ((pt L2 (j+1) - pt L2 j) ^ 2 / 8) ≤ M2)
    (m3 : c3 * ((pt L3 (k+1) - pt L3 k) ^ 2 / 8) ≤ M3) (n1 : m * E1 ≤ M1) (n2 : m * E2 ≤ M2) (n3 : m * E3 ≤ M3)
    (hV : Corners i j k fun a b c => T ≤ V a b c + (m * E1 - M1) + (m * E2 - M2) + (m * E3 - M3))
    {x y z : ℝ} (hx : x ∈ Set.Icc (pt L1 i) (pt L1 (i+1))) (hy : y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)))
    (hz : z ∈ Set.Icc (pt L3 k) (pt L3 (k+1))) : T ≤ f x y z := by
  have one : ∀ {a b c ν E M t : ℝ}, a < b → t ∈ Set.Icc a b → E ≤ ν * ((b - a) ^ 2 / 8) → c * ((b - a) ^ 2 / 8) ≤ M → m * E ≤ M →
      m * E - M ≤ -((c - m * ν) * bump a b t) := by
    intro a b c ν E M t ab ht h1 h2 h3
    have b0 := bump_nonneg ht
    have b1 := bump_le a b t
    have h4 := mul_le_mul_of_nonneg_left h1 hm
    rcases le_total c (m * ν) with l | l
    · have := mul_nonneg (sub_nonneg.mpr l) b0; linarith
    · have := mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr l); linarith
  have k1 := one (pt_lt A1 hi) hx e1 m1 n1
  have k2 := one (pt_lt A2 hj) hy e2 m2 n2
  have k3 := one (pt_lt A3 hk) hz e3 m3 n3
  have g := h x hx y hy z hz
  have l := lerp3_ge (pos_mem (pt_lt A1 hi) hx) (pos_mem (pt_lt A2 hj) hy) (pos_mem (pt_lt A3 hk) hz)
    (V := V) (m := T - ((m * E1 - M1) + (m * E2 - M2) + (m * E3 - M3))) (i := i) (j := j) (k := k) (fun a b c ha hb hc => by
      have := hV a b c ha hb hc; simp only at this ⊢; linarith)
  linarith
end tri
end T21.Face
#print axioms T21.Face.Tri.pay
#print axioms T21.Face.One.sum
