import T21.GenClose
import T21.GenFlip
import T21.GenClass
import T21.HullCertKernel

/-! # The inequality of one hull with free labels and colours

Every vertex `v` has a number `lb v` for the weight of its angles and a colour `col v < 4`; the vector of a side belongs to the colours of the two
vertices opposite to it. The colours need not be the degrees: the proof uses only that the vectors of the two sides of an edge fit together. -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Gen T21.Cls
open T21.Face.K (Fa Pr lane)
open T21.Face (Side Outer GoodS GoodL HC VecP edgeOK bd vS vL leg2)
open scoped Classical

/-- Data of a certificate: weights `m + T.d`, series `H`, vector `b` of the edges, vectors `T.X` of the sides. -/
structure Dat where
  (p : Pr) (m : ℕ) (H : List ℕ) (b : ℕ) (T : Tab)
structure Dat.OK (C : Dat) : Prop where
  len : C.H.length ≤ 35
  side : Side (N := 70) C.p C.H (vS C.b) (vL C.b)
  out : Outer leg2 C.p C.H
  lam : C.m ≤ C.p.lam
  vb : VecP C.b
  vx : ∀ c < 4, ∀ o < 4, VecP (vx C.T.X (c + 4 * o))
  edge : ∀ c < 4, ∀ o < 4, edgeOK C.b (Cls.vx C.T.X (c + 4 * o)) (Cls.vx C.T.X (o + 4 * c)) = true

def long (Y : Config) (x y : Label) : Bool := decide (con% < chord Y x y)
theorem long_symm (Y : Config) (x y : Label) : long Y x y = long Y y x := by unfold long; rw [show chord Y x y = chord Y y x from norm_sub_rev _ _]
theorem long_true {Y : Config} {x y : Label} (h : long Y x y = true) : con% < chord Y x y := of_decide_eq_true h
theorem long_false {Y : Config} {x y : Label} (h : long Y x y = false) : chord Y x y ≤ con% := not_lt.mp (of_decide_eq_false h)

/-- A face with the numbers `q0, q1, q2` at its corners has at least the bound `v l0 l1 l2 / 2^20 - 12`, when `l t` says that the side opposite to the
corner `t` is long; one side is not long. -/
def Good (C : Dat) (q0 q1 q2 : ℕ) (v : Bool → Bool → Bool → ℕ) : Prop :=
  ∀ (D : HC) (Y : Config) (x y z : Label), D.p = C.p → D.m = C.m → D.d x = wt C.T.d q0 → D.d y = wt C.T.d q1 → D.d z = wt C.T.d q2 →
    D.X x y z = vx C.T.X q0 → D.X y x z = vx C.T.X q1 → D.X z x y = vx C.T.X q2 → (∀ a b c, D.X a b c = D.X a c b) →
    ¬ (long Y y z = true ∧ long Y x z = true ∧ long Y x y = true) → D.f {x, y, z} ≤ (v (long Y y z) (long Y x z) (long Y x y) : ℕ) / 2 ^ 20 - 12 →
    ∃ a b c, ({x, y, z} : Finset Label) = {a, b, c} ∧ D.Checked Y a b c

theorem Good.swap {C : Dat} {q0 q1 q2 : ℕ} {v : Bool → Bool → Bool → ℕ} (h : Good C q0 q1 q2 v) : Good C q1 q0 q2 (fun a b c => v b a c) := by
  intro D Y x y z p m d0 d1 d2 x0 x1 x2 s nl f
  obtain ⟨a, b, c, e, k⟩ := h D Y y x z p m d1 d0 d2 x1 x0 (by rw [s, x2]) s (fun l => nl ⟨l.2.1, l.1, by rw [long_symm]; exact l.2.2⟩)
    (by rw [← set_yxz x y z, long_symm Y y x]; exact f)
  exact ⟨a, b, c, (set_yxz x y z).trans e, k⟩
theorem Good.rot {C : Dat} {q0 q1 q2 : ℕ} {v : Bool → Bool → Bool → ℕ} (h : Good C q0 q1 q2 v) : Good C q1 q2 q0 (fun a b c => v c a b) := by
  intro D Y x y z p m d0 d1 d2 x0 x1 x2 s nl f
  obtain ⟨a, b, c, e, k⟩ := h D Y z x y p m d2 d0 d1 x2 (by rw [s, x0]) (by rw [s, x1]) s
    (fun l => nl ⟨by rw [long_symm]; exact l.2.1, by rw [long_symm]; exact l.2.2, l.1⟩) (by rw [← set_zxy x y z, long_symm Y z y, long_symm Y z x]; exact f)
  exact ⟨a, b, c, (set_zxy x y z).trans e, k⟩

section main
variable {T : Atlas} {C : Dat} {Y : Config} {col lb : Label → ℕ}

theorem opp_of (T : Atlas) {x y z : Label} (h : T.turn y z = x) : opp T x y z = T.turn z y := by unfold opp; rw [if_pos h]

/-- number of the corner `x` when the vertex behind the opposite side is `w` -/
def cq (col lb : Label → ℕ) (x w : Label) : ℕ := col x + 4 * col w + 16 * lb x
theorem cq_wt (small : ∀ v, col v < 4) (d : ℕ) (x w : Label) : wt d (cq col lb x w) = wt d (16 * lb x) := by
  have := small x; have := small w
  rw [wt_lab]; congr 2; unfold cq; omega
theorem cq_vx (small : ∀ v, col v < 4) (X : ℕ) (x w : Label) : vx X (cq col lb x w) = vx X (col x + 4 * col w) := by
  have := small x; have := small w
  rw [vx_lab]; congr 1; unfold cq; omega

theorem atlas_bound (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : C.OK) (small : ∀ v, col v < 4) (f : Finset Label → ℝ)
    (face : ∀ x y z, A.atlas.Tri x y z → ∃ v, Good C (cq col lb x (A.atlas.turn z y)) (cq col lb y (A.atlas.turn x z)) (cq col lb z (A.atlas.turn y x)) v ∧
      f {x, y, z} ≤ (v (long Y y z) (long Y x z) (long Y x y) : ℕ) / 2 ^ 20 - 12) :
    Face.e0 C.H + ∑ t ∈ A.atlas.surface, f t - 2 * Real.pi * ∑ v, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * lb v) / 2 ^ 20) ≤ 2 * energy Y := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have eq := tiles_eq A hY.1 hh cap fac
  rw [← eq]
  refine Face.hull_one h07.s07 h07.s11 h07.s15 h07.s19 h07.s23 h07.s24a h07.s24c hY A (p := C.p) (m := C.m) (d := fun v => wt C.T.d (16 * lb v))
    (X := fun x y z => vx C.T.X (col x + 4 * col (opp A.atlas x y z))) (f := f) (H := C.H) (b := C.b) ok.len ok.side ok.out ok.lam
    (fun x y z => by rw [opp_symm]) (fun y z x x' ne t t' => ?_) (fun t ht => ?_)
  · obtain ⟨yz, yx, zx⟩ := distinct (A.tile_card t)
    obtain ⟨-, yx', zx'⟩ := distinct (A.tile_card t')
    rw [eq] at t t'
    have a := third pure t yz yx zx
    have b := third pure t' yz yx' zx'
    have o : opp A.atlas x y z = x' ∧ opp A.atlas x' y z = x := by unfold opp; grind
    rw [o.1, o.2]
    have := Face.edge_sound ok.vb (ok.vx _ (small x) _ (small x')) (ok.vx _ (small x') _ (small x)) (ok.edge _ (small x) _ (small x'))
    exact ⟨fun _ a ha => this _ (by omega), fun _ a ha => this _ (by omega)⟩
  · have ht' := ht
    rw [eq] at ht'
    obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp ht'
    obtain ⟨z, q⟩ := pure x y e
    have ts : A.atlas.tile ⟨(x, y), e⟩ = {x, y, z} := by show ({x, y, A.atlas.turn x y} : Finset Label) = _; rw [q.a.next]
    rw [ts] at ht ⊢
    have nl := not_all_long h07.s16 h07.s19 hY A ht (r.ne q.a.edge) (r.ne q.b.edge) (r.ne q.c.edge)
    obtain ⟨v, g, fv⟩ := face x y z q
    refine g _ Y x y z rfl rfl (cq_wt small ..).symm (cq_wt small ..).symm (cq_wt small ..).symm ?_ ?_ ?_ (fun a b c => ?_)
      (fun l => nl ⟨long_true l.1, by rw [show chord Y z x = chord Y x z from norm_sub_rev _ _]; exact long_true l.2.1, long_true l.2.2⟩) fv
    · rw [cq_vx small]; show vx _ (col x + 4 * col (opp A.atlas x y z)) = _; rw [opp_of _ q.b.next]
    · rw [cq_vx small]; show vx _ (col y + 4 * col (opp A.atlas y x z)) = _; rw [opp_symm, opp_of _ q.c.next]
    · rw [cq_vx small]; show vx _ (col z + 4 * col (opp A.atlas z x y)) = _; rw [opp_of _ q.a.next]
    · show vx _ (col a + 4 * col (opp A.atlas a b c)) = vx _ (col a + 4 * col (opp A.atlas a c b)); rw [opp_symm]

theorem surface_flip (r : T.Regular) (pure : T.Pure) : (flip T).surface = T.surface := by
  ext t; constructor
  · intro h
    obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp h
    obtain ⟨z, q⟩ := pure y x (r.rev e)
    refine mem_image.mpr ⟨⟨(y, x), r.rev e⟩, mem_univ _, ?_⟩
    show ({y, x, T.turn y x} : Finset Label) = {x, y, T.turn y x}
    exact set_yxz ..
  · intro h
    obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨⟨(y, x), r.rev e⟩, mem_univ _, ?_⟩
    show ({y, x, T.turn x y} : Finset Label) = {x, y, T.turn x y}
    exact set_yxz ..

theorem tri_facts (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = flip A.atlas) :
    T.Regular ∧ T.Pure ∧ Fintype.card (Ends T) = 114 := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have cnt := (A.sphere_counts hY.1 hh cap fac deg).2
  rcases hT with rfl | rfl
  · exact ⟨r, pure, by rw [← Atlas.Regular.total_nbr]; exact cnt⟩
  · exact ⟨flip_regular r pure, flip_pure r pure, by rw [← Atlas.Regular.total_nbr]; exact cnt⟩

/-- the same for the triangulation or its mirror image -/
theorem tri_bound (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : C.OK) (hT : T = A.atlas ∨ T = flip A.atlas) (small : ∀ v, col v < 4) (f : Finset Label → ℝ)
    (face : ∀ x y z, T.Tri x y z → ∃ v, Good C (cq col lb x (T.turn z y)) (cq col lb y (T.turn x z)) (cq col lb z (T.turn y x)) v ∧
      f {x, y, z} ≤ (v (long Y y z) (long Y x z) (long Y x y) : ℕ) / 2 ^ 20 - 12) :
    T.Regular ∧ T.Pure ∧ Fintype.card (Ends T) = 114 ∧
    Face.e0 C.H + ∑ t ∈ T.surface, f t - 2 * Real.pi * ∑ v, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * lb v) / 2 ^ 20) ≤ 2 * energy Y := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have cnt := (A.sphere_counts hY.1 hh cap fac deg).2
  rcases hT with rfl | rfl
  · exact ⟨r, pure, by rw [← Atlas.Regular.total_nbr]; exact cnt, atlas_bound h07 hY A ok small f face⟩
  · refine ⟨flip_regular r pure, flip_pure r pure, by rw [← Atlas.Regular.total_nbr]; exact cnt, ?_⟩
    rw [surface_flip r pure]
    refine atlas_bound h07 hY A ok small f fun x y z q => ?_
    obtain ⟨v, g, h⟩ := face y x z (tri_flip r q)
    refine ⟨_, g.swap, ?_⟩
    rw [set_yxz x y z, long_symm Y x y]; exact h
end main
end T21.HC1
