import T21.FaceSide
import T21.FaceAxis

/-! # The angles on a whole grid, from the checks of the node tables -/
noncomputable section
namespace T21.Face
open Real CaseGeometry K

/-- The nodes that are used: the squares of the short sides near the node can have a sum above the bound for the long side. -/
def LvM (a b c : ℕ) : Prop := thrM.getD a 0 < (16384 - (nd axS b).l) + (16384 - (nd axS c).l)
theorem not_dead {x y T : ℕ} (h : T < (16384 - x) + (16384 - y)) : dead x y T = false := by
  have : ¬ dead x y T = true := fun e => absurd (Nat.le_of_ble_eq_true e) (not_le.mpr h)
  simpa using this
/-- The cells whose corners are used have tests for the credits. -/
theorem live_iv {i j k : ℕ} (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) (A : Axis axS) (h : Corners i j k LvM) :
    dead (iv axS j).a (iv axS k).a (thrM.getD i 0) = false := by
  have := h i (j+1) (k+1) (.inl rfl) (.inr rfl) (.inr rfl)
  unfold LvM at this
  rw [(A.step j hj).2.1, (A.step k hk).2.1] at this
  exact not_dead this
theorem live_iv' {i j k : ℕ} (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) (A : Axis axS) (h : Corners i j k LvM) :
    dead (iv axS k).a (iv axS j).a (thrM.getD i 0) = false := by
  have := h i (j+1) (k+1) (.inl rfl) (.inr rfl) (.inr rfl)
  unfold LvM at this
  rw [(A.step j hj).2.1, (A.step k hk).2.1, add_comm] at this
  exact not_dead this
theorem dead_zero {L2 L3 : List Nd} (A2 : Axis L2) (A3 : Axis L3) {j k : ℕ} (hj : j < L2.length) (hk : k < L3.length) :
    dead (nd L2 j).l (nd L3 k).l 0 = false := by
  have := A2.nice j hj
  have := A3.nice k hk
  exact not_dead (by omega)

/-- The grid of the nodes in `P`. -/
structure AngGrid (L1 L2 L3 : List Nd) (P : ℕ → ℕ → ℕ → Prop) (T1 T2 T3 A : ℕ → ℕ → ℕ → ℕ) : Prop where
  ax1 : Axis L1
  ax2 : Axis L2
  ax3 : Axis L3
  node : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P → Corners i j k fun a b c =>
    ∃ r1 r2 r3 d, Cut L1 i a r1 ∧ Cut L2 j b r2 ∧ Cut L3 k c r3 ∧ nodeOK r1 r2 r3 d (T1 a b c) (T2 a b c) (T3 a b c) (A a b c) = true
  cred1 : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P →
    ∃ e d, credOK (iv L1 i) (iv L2 j) (iv L3 k) e d = true
  cred2 : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P →
    ∃ e d, credOK (iv L2 j) (iv L1 i) (iv L3 k) e d = true
  cred3 : ∀ i j k, i + 1 < L1.length → j + 1 < L2.length → k + 1 < L3.length → Corners i j k P →
    ∃ e d, credOK (iv L3 k) (iv L1 i) (iv L2 j) e d = true

theorem slab_node {q n : ℕ} {a : Nd} {L2 L3 : List Nd} {D T1 T2 T3 A : ℕ} (h : slabOK q n a L2 L3 D T1 T2 T3 A = true)
    {j k : ℕ} (hj : j < L2.length) (hk : k < L3.length) (hq : dead (nd L2 j).l (nd L3 k).l q = false) :
    nodeOK a (nd L2 j) (nd L3 k) (lane D (n * j + k)) (lane T1 (n * j + k)) (lane T2 (n * j + k)) (lane T3 (n * j + k))
      (lane A (n * j + k)) = true := by
  have h1 := allL_get h hj ⟨0, 0, 0, 0, 0⟩
  have h2 := allL_get h1 hk ⟨0, 0, 0, 0, 0⟩
  simp only [zero_add] at h2
  have h3 : (nodeOK a (nd L2 j) (nd L3 k) (lane D (n * j + k)) (lane T1 (n * j + k))
    (lane T2 (n * j + k)) (lane T3 (n * j + k)) (lane A (n * j + k)) || dead (nd L2 j).l (nd L3 k).l q) = true := h2
  rwa [hq, Bool.or_false] at h3

theorem cred_node {dd : ℕ → Iv → Iv → Bool} {n : ℕ} {z : Iv} {L2 L3 : List Nd} {T : ℕ} (h : creditOK dd n z (ivs L2) (ivs L3) T = true)
    {j k : ℕ} (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) (hq : dd j (iv L2 j) (iv L3 k) = false) :
    ∃ e d, credOK z (iv L2 j) (iv L3 k) e d = true := by
  have h1 := allL_get h (ivs_get hj).1 ⟨0, 0, 0⟩
  have h2 := allL_get h1 (ivs_get hk).1 ⟨0, 0, 0⟩
  rw [(ivs_get hj).2, (ivs_get hk).2] at h2
  simp only [zero_add] at h2
  refine ⟨Nat.mod (lane T (n * j + k)) 4294967296, (lane T (n * j + k)) >>> 32, ?_⟩
  have h3 : (credOK z (iv L2 j) (iv L3 k) (Nat.mod (lane T (n * j + k)) 4294967296)
    ((lane T (n * j + k)) >>> 32) || dd j (iv L2 j) (iv L3 k)) = true := h2
  rwa [hq, Bool.or_false] at h3

/-- Nodes that are tested with both neighbours. -/
theorem node_full {L1 L2 L3 : List Nd} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {T1 T2 T3 A : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ i < L1.length, ∀ j < L2.length, ∀ k < L3.length, ∃ d, nodeOK (nd L1 i) (nd L2 j) (nd L3 k) d (T1 i j k) (T2 i j k) (T3 i j k) (A i j k) = true)
    {i j k : ℕ} (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) : Corners i j k fun a b c =>
    ∃ r1 r2 r3 d, Cut L1 i a r1 ∧ Cut L2 j b r2 ∧ Cut L3 k c r3 ∧ nodeOK r1 r2 r3 d (T1 a b c) (T2 a b c) (T3 a b c) (A a b c) = true := by
  intro a b c ha hb hc
  obtain ⟨d, g⟩ := h a (by omega) b (by omega) c (by omega)
  exact ⟨_, _, _, d, Cut.self A1 hi ha, Cut.self A2 hj hb, Cut.self A3 hk hc, g⟩

theorem slab_cut {q1 q n : ℕ} {a : Nd} {L2 L3 : List Nd} {D T1 T2 T3 A : ℕ} (h : slabCut q1 q n a L2 L3 D T1 T2 T3 A = true)
    {j k : ℕ} (hj : j < L2.length) (hk : k < L3.length) (hq : dead (nd L2 j).l (nd L3 k).l q = false) :
    nodeOK (cond (dead (nd L2 j).l (nd L3 k).l q1) (cutL a) a) (cond (dead (nd L2 j).x (nd L3 k).l q) (cutH (nd L2 j)) (nd L2 j))
      (cond (dead (nd L2 j).l (nd L3 k).x q) (cutH (nd L3 k)) (nd L3 k)) (lane D (n * j + k)) (lane T1 (n * j + k)) (lane T2 (n * j + k))
      (lane T3 (n * j + k)) (lane A (n * j + k)) = true := by
  have h1 := allL_get h hj ⟨0, 0, 0, 0, 0⟩
  have h2 := allL_get h1 hk ⟨0, 0, 0, 0, 0⟩
  simp only [zero_add] at h2
  have h3 : (nodeOK (cond (dead (nd L2 j).l (nd L3 k).l q1) (cutL a) a) (cond (dead (nd L2 j).x (nd L3 k).l q) (cutH (nd L2 j)) (nd L2 j))
      (cond (dead (nd L2 j).l (nd L3 k).x q) (cutH (nd L3 k)) (nd L3 k)) (lane D (n * j + k)) (lane T1 (n * j + k)) (lane T2 (n * j + k))
      (lane T3 (n * j + k)) (lane A (n * j + k)) || dead (nd L2 j).l (nd L3 k).l q) = true := h2
  rwa [hq, Bool.or_false] at h3

/-- One long side: a cell whose corners are used lies in the part around each corner that the test pays for. -/
theorem node_cut (A1 : Axis axL) (A2 : Axis axS) {D T1 T2 T3 A : ℕ → ℕ}
    (h : ∀ i < axL.length, slabCut (thrM.getD (i-1) 0) (thrM.getD i 0) 40 (nd axL i) axS axS (D i) (T1 i) (T2 i) (T3 i) (A i) = true)
    {i j k : ℕ} (hi : i + 1 < axL.length) (hj : j + 1 < axS.length) (hk : k + 1 < axS.length) (lv : Corners i j k LvM) : Corners i j k fun a b c =>
    ∃ r1 r2 r3 d, Cut axL i a r1 ∧ Cut axS j b r2 ∧ Cut axS k c r3 ∧ nodeOK r1 r2 r3 d (lane (T1 a) (40 * b + c)) (lane (T2 a) (40 * b + c))
      (lane (T3 a) (40 * b + c)) (lane (A a) (40 * b + c)) = true := by
  intro a b c ha hb hc
  have g := slab_cut (h a (by omega)) (j := b) (k := c) (by omega) (by omega) (not_dead (lv a b c ha hb hc))
  refine ⟨_, _, _, _, ?_, ?_, ?_, g⟩
  · rcases ha with rfl | rfl
    · cases dead (nd axS b).l (nd axS c).l (thrM.getD (a-1) 0)
      exacts [Cut.self A1 hi (.inl rfl), Cut.low A1 hi]
    · have e : dead (nd axS b).l (nd axS c).l (thrM.getD (i+1-1) 0) = false := not_dead (lv i b c (.inl rfl) hb hc)
      rw [e]; exact Cut.self A1 hi (.inr rfl)
  · rcases hb with rfl | rfl
    · have t := lv a (b+1) c ha (.inr rfl) hc
      unfold LvM at t
      rw [(A2.step b hj).2.1] at t
      rw [not_dead t]; exact Cut.self A2 hj (.inl rfl)
    · cases dead (nd axS (j+1)).x (nd axS c).l (thrM.getD a 0)
      exacts [Cut.self A2 hj (.inr rfl), Cut.high A2 hj]
  · rcases hc with rfl | rfl
    · have t := lv a b (c+1) ha hb (.inr rfl)
      unfold LvM at t
      rw [(A2.step c hk).2.1] at t
      rw [not_dead t]; exact Cut.self A2 hk (.inl rfl)
    · cases dead (nd axS b).l (nd axS (k+1)).x (thrM.getD a 0)
      exacts [Cut.self A2 hk (.inr rfl), Cut.high A2 hk]

/-- Credit of a node, in the unit 1. -/
def cr (L : List Nd) (i : ℕ) : ℝ := (nd L i).e / 2 ^ 30
theorem cr_le (L : List Nd) (i : ℕ) : cr L i ≤ (iv L i).e / 2 ^ 30 ∧ cr L (i+1) ≤ (iv L i).e / 2 ^ 30 := by
  have e : ((iv L i).e : ℝ) = max ((nd L i).e : ℝ) ((nd L (i+1)).e) := by
    show ((mx _ _ : ℕ) : ℝ) = _; rw [mx_eq, Nat.cast_max]
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (le_max_left ..) (by positivity), div_le_div_of_nonneg_right (le_max_right ..) (by positivity)⟩

variable {L1 L2 L3 : List Nd} {P : ℕ → ℕ → ℕ → Prop} {T1 T2 T3 A : ℕ → ℕ → ℕ → ℕ}

theorem Tri.of_low {f : ℝ → ℝ → ℝ → ℝ} (A1 : Axis L1) (A2 : Axis L2) (A3 : Axis L3) {i j k : ℕ}
    (hi : i + 1 < L1.length) (hj : j + 1 < L2.length) (hk : k + 1 < L3.length) {v : ℕ → ℕ → ℕ → ℝ}
    (h : Corners i j k fun a b c => ∃ r1 r2 r3, Cut L1 i a r1 ∧ Cut L2 j b r2 ∧ Cut L3 k c r3 ∧ Low f r1 r2 r3 (v a b c)) : Tri L1 L2 L3 i j k f v 0 0 0 :=
  fun x hx y hy z hz => by have := Low.cells A1 A2 A3 hi hj hk h hx hy hz; linarith

/-- The angles on a cell whose corners are used. -/
theorem AngGrid.cell (G : AngGrid L1 L2 L3 P T1 T2 T3 A) {i j k : ℕ} (hi : i + 1 < L1.length) (hj : j + 1 < L2.length)
    (hk : k + 1 < L3.length) (hq : Corners i j k P) :
    (∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)), 0 < Δ x y z) ∧
    Tri L1 L2 L3 i j k (fun x y z => angle x y z) (fun a b c => (T1 a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    Tri L1 L2 L3 i j k (fun x y z => angle y x z) (fun a b c => (T2 a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    Tri L1 L2 L3 i j k (fun x y z => angle z x y) (fun a b c => (T3 a b c : ℝ) / 2 ^ 30) 0 0 0 ∧
    ∃ ν1 ν2 ν3 : ℝ, ((iv L1 i).e : ℝ) / 2 ^ 30 ≤ ν1 * ((pt L1 (i+1) - pt L1 i) ^ 2 / 8) ∧
      ((iv L2 j).e : ℝ) / 2 ^ 30 ≤ ν2 * ((pt L2 (j+1) - pt L2 j) ^ 2 / 8) ∧
      ((iv L3 k).e : ℝ) / 2 ^ 30 ≤ ν3 * ((pt L3 (k+1) - pt L3 k) ^ 2 / 8) ∧
      Tri L1 L2 L3 i j k (fun x y z => asum x y z) (fun a b c => (A a b c : ℝ) / 2 ^ 30 - (cr L1 a + cr L2 b + cr L3 c)) (-ν1) (-ν2) (-ν3) := by
  have N := G.node i j k hi hj hk hq
  have D : ∀ x ∈ Set.Icc (pt L1 i) (pt L1 (i+1)), ∀ y ∈ Set.Icc (pt L2 j) (pt L2 (j+1)), ∀ z ∈ Set.Icc (pt L3 k) (pt L3 (k+1)),
      0 < Δ x y z := fun x hx y hy z hz => by
    obtain ⟨r1, r2, r3, d, c1, c2, c3, h⟩ := N i j k (.inl rfl) (.inl rfl) (.inl rfl)
    exact (node_sound c1.nice c2.nice c3.nice h).1 x (c1.mem hx) y (c2.mem hy) z (c3.mem hz)
  refine ⟨D, Tri.of_low G.ax1 G.ax2 G.ax3 hi hj hk fun a b c ha hb hc => by
      obtain ⟨r1, r2, r3, d, c1, c2, c3, h⟩ := N a b c ha hb hc
      exact ⟨r1, r2, r3, c1, c2, c3, (node_sound c1.nice c2.nice c3.nice h).2.1⟩,
    Tri.of_low G.ax1 G.ax2 G.ax3 hi hj hk fun a b c ha hb hc => by
      obtain ⟨r1, r2, r3, d, c1, c2, c3, h⟩ := N a b c ha hb hc
      exact ⟨r1, r2, r3, c1, c2, c3, (node_sound c1.nice c2.nice c3.nice h).2.2.1⟩,
    Tri.of_low G.ax1 G.ax2 G.ax3 hi hj hk fun a b c ha hb hc => by
      obtain ⟨r1, r2, r3, d, c1, c2, c3, h⟩ := N a b c ha hb hc
      exact ⟨r1, r2, r3, c1, c2, c3, (node_sound c1.nice c2.nice c3.nice h).2.2.2.1⟩, ?_⟩
  have lt : ∀ {L : List Nd} (_ : Axis L) {i : ℕ}, i + 1 < L.length → (iv L i).a < (iv L i).b ∧ (iv L i).b < 16384 := fun AX i hi =>
    ⟨(AX.step _ hi).2.2.1, lt_of_le_of_lt (AX.nice _ hi).2.1 (AX.nice _ hi).2.2⟩
  obtain ⟨e1, d1, c1⟩ := G.cred1 i j k hi hj hk hq
  obtain ⟨e2, d2, c2⟩ := G.cred2 i j k hi hj hk hq
  obtain ⟨e3, d3, c3⟩ := G.cred3 i j k hi hj hk hq
  obtain ⟨ν1, n1, m1⟩ := cred_sound (lt G.ax1 hi).1 (lt G.ax1 hi).2 (lt G.ax2 hj).2 (lt G.ax3 hk).2 (fun x hx y hy z hz => D x hx y hy z hz) c1
  obtain ⟨ν2, n2, m2⟩ := cred_sound (lt G.ax2 hj).1 (lt G.ax2 hj).2 (lt G.ax1 hi).2 (lt G.ax3 hk).2 (fun y hy x hx z hz => by
    have := D x hx y hy z hz
    have s : Δ y x z = Δ x y z := by unfold Δ; ring
    rwa [s]) c2
  obtain ⟨ν3, n3, m3⟩ := cred_sound (lt G.ax3 hk).1 (lt G.ax3 hk).2 (lt G.ax1 hi).2 (lt G.ax2 hj).2 (fun z hz x hx y hy => by
    have := D x hx y hy z hz
    have s : Δ z x y = Δ x y z := by unfold Δ; ring
    rwa [s]) c3
  refine ⟨ν1, ν2, ν3, n1, n2, n3, fun x hx y hy z hz => ?_⟩
  have g := curved3 (f := asum) (X := pt L1) (Y := pt L2) (Z := pt L3) hx hy hz (pt_lt G.ax1 hi) (pt_lt G.ax2 hj)
    (fun y hy z hz => m1 y hy z hz)
    (fun x hx z hz => by have := m2 x hx z hz; simp only [asum_swap] at this; exact this)
    (fun x hx y hy => by have := m3 x hx y hy; simp only [asum_rot] at this; exact this)
  refine le_trans (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right ?_ _) _) _) g
  refine lerp3_mono (pos_mem (pt_lt G.ax1 hi) hx) (pos_mem (pt_lt G.ax2 hj) hy) (pos_mem (pt_lt G.ax3 hk) hz) fun a b c ha hb hc => ?_
  obtain ⟨r1, r2, r3, d, c1, c2, c3, h⟩ := N a b c ha hb hc
  have := (node_sound c1.nice c2.nice c3.nice h).2.2.2.2
  rw [c1.point, c2.point, c3.point, c1.ee, c2.ee, c3.ee] at this
  have r : ((nd L1 a).e + (nd L2 b).e + (nd L3 c).e : ℝ) / 2 ^ 30 = cr L1 a + cr L2 b + cr L3 c := by unfold cr; ring
  rw [r] at this
  show _ ≤ asum (pt L1 a) (pt L2 b) (pt L3 c)
  linarith
end T21.Face
#print axioms T21.Face.node_cut
#print axioms T21.Face.AngGrid.cell
