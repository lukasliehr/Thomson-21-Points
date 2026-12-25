import T21.FaceRow
import T21.FaceAng

/-! # From inequalities at the nodes to all chords of a box -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

variable {L1 L2 L3 : List Nd} {Lv : ℕ → ℕ → ℕ → Prop} {T1 T2 T3 A : ℕ → ℕ → ℕ → ℕ}

/-- A transfer is added to a side function. -/
theorem SideP.add_pl {L : List Nd} (AX : Axis L) {i : ℕ} (hi : i + 1 < L.length) {f : ℝ → ℝ} {β : ℕ → ℝ} {Λ d : ℝ}
    (h : SideP L i f β Λ d) (t : ℕ → ℝ) : SideP L i (fun u => f u + plf L t u) (fun a => β a + t a) Λ d := by
  obtain ⟨v, c, M, h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, M, h1.add (One.pl AX t hi), by rwa [add_zero], h3, ?_, ?_⟩
  · show β i + t i + M ≤ v i + t i; linarith
  · show β (i+1) + t (i+1) + M ≤ v (i+1) + t (i+1); linarith

/-- The face function on one cell. `P` is the part with products of different variables. -/
theorem face_cell (G : AngGrid L1 L2 L3 Lv T1 T2 T3 A) {m d1 d2 d3 Λ : ℝ} (hm : 0 ≤ m) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3)
    (hΛ : m ≤ Λ) {i j k : ℕ} (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length)
    (hq : Corners i j k Lv) {f1 f2 f3 : ℝ → ℝ} {β1 β2 β3 : ℕ → ℝ} {e1 e2 e3 : ℝ}
    (S1 : SideP L1 i f1 β1 Λ e1) (S2 : SideP L2 j f2 β2 Λ e2) (S3 : SideP L3 k f3 β3 Λ e3)
    {P : ℝ → ℝ → ℝ → ℝ} {Pv : ℕ → ℕ → ℕ → ℝ} (HP : Tri L1 L2 L3 i j k P Pv e1 e2 e3) {T : ℝ}
    (hV : Corners i j k fun a b c => T ≤ m * (A a b c / 2 ^ 30) + d1 * (T1 a b c / 2 ^ 30) + d2 * (T2 a b c / 2 ^ 30)
      + d3 * (T3 a b c / 2 ^ 30) + β1 a + β2 b + β3 c + Pv a b c)
    {x y z : ℝ} (hx : x ∈ Set.Icc (pt L1 i) (pt L1 (i+1))) (hy : y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)))
    (hz : z ∈ Set.Icc (pt L3 k) (pt L3 (k+1))) :
    T ≤ f1 x + f2 y + f3 z + P x y z + ((m + d1) * angle x y z + (m + d2) * angle y x z + (m + d3) * angle z x y) := by
  obtain ⟨-, t1, t2, t3, ν1, ν2, ν3, n1, n2, n3, ts⟩ := G.cell hi hj hk hq
  obtain ⟨v1, c1, M1, o1, p1, r1, a1, b1⟩ := S1
  obtain ⟨v2, c2, M2, o2, p2, r2, a2, b2⟩ := S2
  obtain ⟨v3, c3, M3, o3, p3, r3, a3, b3⟩ := S3
  have E0 : ∀ (L : List Nd) (i : ℕ), 0 ≤ ((iv L i).e : ℝ) / 2 ^ 30 := fun L i => div_nonneg (Nat.cast_nonneg _) (by positivity)
  have W := ((((((ts.smul hm).add (t1.smul h1)).add (t2.smul h2)).add (t3.smul h3)).add HP).add
    (Tri.fst (L2 := L2) (L3 := L3) (j := j) (k := k) o1)).add ((Tri.snd (L1 := L1) (L3 := L3) (i := i) (k := k) o2).add
      (Tri.trd (L1 := L1) (L2 := L2) (i := i) (j := j) o3))
  have W' : Tri L1 L2 L3 i j k _ _ ((c1 + e1) - m * ν1) ((c2 + e2) - m * ν2) ((c3 + e3) - m * ν3) := fun x hx y hy z hz =>
    le_trans (le_of_eq (by ring)) (W x hx y hy z hz)
  have := Tri.pay (T := T) G.ax1 G.ax2 G.ax3 hi hj hk W' n1 n2 n3 hm p1 p2 p3
    (le_trans (mul_le_mul_of_nonneg_right hΛ (E0 ..)) r1) (le_trans (mul_le_mul_of_nonneg_right hΛ (E0 ..)) r2)
    (le_trans (mul_le_mul_of_nonneg_right hΛ (E0 ..)) r3) (fun a b c ha hb hc => ?_) hx hy hz
  · refine this.trans (le_of_eq ?_)
    unfold asum; ring
  · have g := hV a b c ha hb hc
    have w : ∀ {L : List Nd} {i a : ℕ} {β v : ℕ → ℝ} {M : ℝ}, β i + M ≤ v i → β (i+1) + M ≤ v (i+1) → (a = i ∨ a = i + 1) →
        β a + M ≤ v a ∧ m * cr L a ≤ m * ((iv L i).e / 2 ^ 30) := by
      intro L i a β v M h1 h2 ha
      rcases ha with rfl | rfl
      · exact ⟨h1, mul_le_mul_of_nonneg_left (cr_le L a).1 hm⟩
      · exact ⟨h2, mul_le_mul_of_nonneg_left (cr_le L i).2 hm⟩
    obtain ⟨g1, g1'⟩ := w (L := L1) a1 b1 ha
    obtain ⟨g2, g2'⟩ := w (L := L2) a2 b2 hb
    obtain ⟨g3, g3'⟩ := w (L := L3) a3 b3 hc
    simp only at g ⊢
    linarith

/-- One cell; `Lv`: the nodes that are used. -/
theorem face_at (G : AngGrid L1 L2 L3 Lv T1 T2 T3 A) {m d1 d2 d3 Λ : ℝ} (hm : 0 ≤ m) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3)
    (hΛ : m ≤ Λ) {i j k : ℕ} (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length)
    {f1 f2 f3 : ℝ → ℝ} {β1 β2 β3 : ℕ → ℝ} {e1 e2 e3 : ℝ} (S1 : SideP L1 i f1 β1 Λ e1) (S2 : SideP L2 j f2 β2 Λ e2) (S3 : SideP L3 k f3 β3 Λ e3)
    {P : ℝ → ℝ → ℝ → ℝ} {Pv : ℕ → ℕ → ℕ → ℝ} (HP : Tri L1 L2 L3 i j k P Pv e1 e2 e3) {T : ℝ}
    (hV : ∀ a < L1.length, ∀ b < L2.length, ∀ c < L3.length, Lv a b c →
      T ≤ m * (A a b c / 2 ^ 30) + d1 * (T1 a b c / 2 ^ 30) + d2 * (T2 a b c / 2 ^ 30)
      + d3 * (T3 a b c / 2 ^ 30) + β1 a + β2 b + β3 c + Pv a b c)
    {x y z : ℝ} (ix : x ∈ Set.Icc (pt L1 i) (pt L1 (i+1))) (jy : y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)))
    (kz : z ∈ Set.Icc (pt L3 k) (pt L3 (k+1))) (live : Corners i j k Lv) :
    0 < Δ x y z ∧
    T ≤ f1 x + f2 y + f3 z + P x y z + ((m + d1) * angle x y z + (m + d2) * angle y x z + (m + d3) * angle z x y) := by
  refine ⟨(G.cell hi hj hk live).1 x ix y jy z kz, face_cell G hm h1 h2 h3 hΛ hi hj hk live S1 S2 S3 HP (fun a b c ha hb hc => ?_) ix jy kz⟩
  exact hV a (by omega) b (by omega) c (by omega) (live a b c ha hb hc)

/-- A cell is part of the axis. -/
theorem cell_box {L : List Nd} (AX : Axis L) {n : ℕ} (hl : L.length = n + 2) {i : ℕ} (hi : i + 1 < L.length) {t : ℝ}
    (h : t ∈ Set.Icc (pt L i) (pt L (i+1))) : t ∈ Set.Icc (pt L 0) (pt L (n+1)) := by
  have mono : ∀ a b, a ≤ b → b < L.length → pt L a ≤ pt L b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (pt_lt AX hb).le
  exact ⟨(mono 0 i (Nat.zero_le _) (by omega)).trans h.1, h.2.trans (mono _ _ (by omega) (by omega))⟩
/-- A point between two nodes is in a cell between them. -/
theorem cell_range {L : List Nd} {n0 n1 : ℕ} (h01 : n0 < n1) (hn : n1 < L.length) {t : ℝ} (h0 : pt L n0 ≤ t) (h1 : t ≤ pt L n1) :
    ∃ i, i + 1 < L.length ∧ (n0 ≤ i ∧ i ≤ n1) ∧ (n0 ≤ i + 1 ∧ i + 1 ≤ n1) ∧ t ∈ Set.Icc (pt L i) (pt L (i+1)) := by
  induction n1, h01 using Nat.le_induction with
  | base => exact ⟨n0, hn, by omega, by omega, h0, h1⟩
  | succ n h ih =>
    rcases le_total t (pt L n) with c | c
    · obtain ⟨i, a, b, d, e⟩ := ih (by omega) c; exact ⟨i, a, by omega, by omega, e⟩
    · have : n0 + 1 ≤ n := h
      exact ⟨n, hn, by omega, by omega, c, h1⟩
end T21.Face
#print axioms T21.Face.face_cell
#print axioms T21.Face.face_at
