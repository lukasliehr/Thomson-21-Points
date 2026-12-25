import T21.HullCertFit

/-! # The inequality of one hull with a vector for every side

As `HullCertGeo` and `HullCertFit`, but every one of the 114 sides has its own vector and every vertex its own weight; only the two vectors at an edge have to
fit together (`edgeOK`). The labelling `φ` of the hull code is a hypothesis here. The case of 16 vectors with numbers `k < 16` is at the end. -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 CaseGeometry T21.Gen
open T21.Cls hiding byt lab1
open T21.Face.K (Fa Pr lane)
open T21.Face (Side Outer GoodS GoodL HC VecP edgeOK bd vS vL leg2)
open scoped Classical

/-- the number of the other side of the same edge -/
def sw (k : ℕ) : ℕ := k / 4 + 4 * (k % 4)
theorem sw_lt {k : ℕ} (h : k < 16) : sw k < 16 := by unfold sw; omega
theorem sw_sw {k : ℕ} (h : k < 16) : sw (sw k) = k := by unfold sw; omega

/-- the two triangles at an edge are different -/
theorem turn_ne {T : Atlas} (r : T.Regular) (pure : T.Pure) {x y z : Label} (t : T.Tri x y z) : T.turn z y ≠ x := by
  intro h
  obtain ⟨w, q⟩ := pure z y (r.rev t.b.edge)
  have e : w = x := by rw [← h]; exact q.a.next.symm
  subst e
  -- the neighbours of `w` are `y` and `z` only
  have all : ∀ i, T.edge i w → i = y ∨ i = z := fun i hi =>
    r.cycle w (fun i => i = y ∨ i = z) (by
      rintro i - (rfl | rfl)
      · exact .inr q.b.next
      · exact .inl t.c.next) y (r.rev t.a.edge) (.inl rfl) i hi
  have sub : T.nbr w ⊆ {y, z} := fun i hi => by
    have := all i (r.rev (mem_filter.mp hi).2)
    simpa using this
  have := (card_le_card sub).trans card_le_two
  have := r.degree w
  omega

/-- the data that do not depend on the hull: weights at least `m`, series `H`, vector `b` of the edges -/
structure Core (p : Pr) (m : ℕ) (H : List ℕ) (b : ℕ) : Prop where
  len : H.length ≤ 35
  side : Side (N := 70) p H (vS b) (vL b)
  out : Outer leg2 p H
  lam : m ≤ p.lam
  vb : VecP b
theorem Dat.OK.core {C : Dat} (ok : C.OK) : Core C.p C.m C.H C.b := ⟨ok.len, ok.side, ok.out, ok.lam, ok.vb⟩

/-- `Good` with weights and vectors instead of numbers -/
def GoodV (p : Pr) (m d0 d1 d2 x0 x1 x2 : ℕ) (v : Bool → Bool → Bool → ℕ) : Prop :=
  ∀ (D : HC) (Y : Config) (x y z : Label), D.p = p → D.m = m → D.d x = d0 → D.d y = d1 → D.d z = d2 →
    D.X x y z = x0 → D.X y x z = x1 → D.X z x y = x2 → (∀ a b c, D.X a b c = D.X a c b) →
    ¬ (long Y y z = true ∧ long Y x z = true ∧ long Y x y = true) → D.f {x, y, z} ≤ (v (long Y y z) (long Y x z) (long Y x y) : ℕ) / 2 ^ 20 - 12 →
    ∃ a b c, ({x, y, z} : Finset Label) = {a, b, c} ∧ D.Checked Y a b c
theorem Good.toV {C : Dat} {q0 q1 q2 : ℕ} {v : Bool → Bool → Bool → ℕ} (h : Good C q0 q1 q2 v) :
    GoodV C.p C.m (wt C.T.d q0) (wt C.T.d q1) (wt C.T.d q2) (vx C.T.X q0) (vx C.T.X q1) (vx C.T.X q2) v := h
theorem GoodV.swap {p : Pr} {m d0 d1 d2 x0 x1 x2 : ℕ} {v : Bool → Bool → Bool → ℕ} (h : GoodV p m d0 d1 d2 x0 x1 x2 v) :
    GoodV p m d1 d0 d2 x1 x0 x2 (fun a b c => v b a c) := by
  intro D Y x y z p m d0 d1 d2 x0 x1 x2 s nl f
  obtain ⟨a, b, c, e, k⟩ := h D Y y x z p m d1 d0 d2 x1 x0 (by rw [s, x2]) s (fun l => nl ⟨l.2.1, l.1, by rw [long_symm]; exact l.2.2⟩)
    (by rw [← set_yxz x y z, long_symm Y y x]; exact f)
  exact ⟨a, b, c, (set_yxz x y z).trans e, k⟩
theorem GoodV.rot {p : Pr} {m d0 d1 d2 x0 x1 x2 : ℕ} {v : Bool → Bool → Bool → ℕ} (h : GoodV p m d0 d1 d2 x0 x1 x2 v) :
    GoodV p m d1 d2 d0 x1 x2 x0 (fun a b c => v c a b) := by
  intro D Y x y z p m d0 d1 d2 x0 x1 x2 s nl f
  obtain ⟨a, b, c, e, k⟩ := h D Y z x y p m d2 d0 d1 x2 (by rw [s, x0]) (by rw [s, x1]) s
    (fun l => nl ⟨by rw [long_symm]; exact l.2.1, by rw [long_symm]; exact l.2.2, l.1⟩) (by rw [← set_zxy x y z, long_symm Y z y, long_symm Y z x]; exact f)
  exact ⟨a, b, c, (set_zxy x y z).trans e, k⟩

section main
variable {T : Atlas} {Y : Config} {κ : Label → Label → ℕ} {p : Pr} {m b : ℕ} {H : List ℕ} {dw : Label → ℕ}

/-- number of the side `y z` of the triangle with the third corner `x` -/
def sn (T : Atlas) (κ : Label → Label → ℕ) (x y z : Label) : ℕ :=
  if T.turn y z = x ∧ T.turn z y ≠ x then κ y z else if T.turn z y = x ∧ T.turn y z ≠ x then κ z y else 0
theorem sn_symm (T : Atlas) (κ : Label → Label → ℕ) (x y z : Label) : sn T κ x y z = sn T κ x z y := by
  unfold sn; by_cases a : T.turn y z = x <;> by_cases b : T.turn z y = x <;> simp [a, b]
theorem sn_of {x y z : Label} (h : T.turn y z = x) (h' : T.turn z y ≠ x) : sn T κ x y z = κ y z := by unfold sn; rw [if_pos ⟨h, h'⟩]

theorem face_short (h07 : Known) (hY : minimizes Y) (A : Faceted Y) {x y z : Label} (q : A.atlas.Tri x y z) :
    ¬ (long Y y z = true ∧ long Y x z = true ∧ long Y x y = true) := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have eq := tiles_eq A hY.1 hh cap fac
  have ht : ({x, y, z} : Finset Label) ∈ A.tiles := by
    rw [eq]; refine mem_image.mpr ⟨⟨(x, y), q.a.edge⟩, mem_univ _, ?_⟩
    show ({x, y, A.atlas.turn x y} : Finset Label) = _; rw [q.a.next]
  have nl := not_all_long h07.s16 h07.s19 hY A ht (r.ne q.a.edge) (r.ne q.b.edge) (r.ne q.c.edge)
  exact fun l => nl ⟨long_true l.1, by rw [show chord Y z x = chord Y x z from norm_sub_rev _ _]; exact long_true l.2.1, long_true l.2.2⟩

theorem atlas_boundV (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : Core p m H b) (vec : ∀ y z, VecP (κ y z))
    (swp : ∀ y z, A.atlas.edge y z → edgeOK b (κ y z) (κ z y) = true) (f : Finset Label → ℝ)
    (face : ∀ x y z, A.atlas.Tri x y z → ∃ v, GoodV p m (dw x) (dw y) (dw z) (κ y z) (κ z x) (κ x y) v ∧
      f {x, y, z} ≤ (v (long Y y z) (long Y x z) (long Y x y) : ℕ) / 2 ^ 20 - 12) :
    Face.e0 H + ∑ t ∈ A.atlas.surface, f t - 2 * Real.pi * ∑ v, ((m : ℝ) / 2 ^ 20 + dw v / 2 ^ 20) ≤ 2 * energy Y := by
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have deg := A.lower_degree hY.1 hh cap fac
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have eq := tiles_eq A hY.1 hh cap fac
  rw [← eq]
  refine Face.hull_one h07.s07 h07.s11 h07.s15 h07.s19 h07.s23 h07.s24a h07.s24c hY A (p := p) (m := m) (d := dw)
    (X := sn A.atlas κ) (f := f) (H := H) (b := b) ok.len ok.side ok.out ok.lam
    (fun x y z => sn_symm ..) (fun y z x x' ne t t' => ?_) (fun t ht => ?_)
  · obtain ⟨yz, yx, zx⟩ := distinct (A.tile_card t)
    obtain ⟨-, yx', zx'⟩ := distinct (A.tile_card t')
    rw [eq] at t t'
    have a := third pure t yz yx zx
    have a' := third pure t' yz yx' zx'
    have ed : A.atlas.edge y z ∧ A.atlas.edge z y := by
      obtain ⟨⟨⟨u, v⟩, e⟩, -, h⟩ := mem_image.mp t
      obtain ⟨w, q⟩ := pure u v e
      have h : ({u, v, A.atlas.turn u v} : Finset Label) = {y, z, x} := h
      rw [q.a.next] at h
      have my : y ∈ ({u, v, w} : Finset Label) := by rw [h]; simp
      have mz : z ∈ ({u, v, w} : Finset Label) := by rw [h]; simp
      simp only [mem_insert, mem_singleton] at my mz
      have e1 := q.a.edge; have e2 := q.b.edge; have e3 := q.c.edge
      have f1 := r.rev e1; have f2 := r.rev e2; have f3 := r.rev e3
      rcases my with rfl | rfl | rfl <;> rcases mz with rfl | rfl | rfl <;> first | exact absurd rfl yz | exact ⟨by assumption, by assumption⟩
    have key : ∀ i < 61, Face.K.lane (sn A.atlas κ x y z) i + Face.K.lane (sn A.atlas κ x' y z) i ≤ 2 * Face.K.lane b i := by
      rcases a with a | a <;> rcases a' with a' | a'
      · exact absurd (a.symm.trans a') ne
      · rw [sn_of a (by rw [a']; exact ne.symm), sn_symm A.atlas κ x', sn_of a' (by rw [a]; exact ne)]
        exact Face.edge_sound ok.vb (vec _ _) (vec _ _) (swp y z ed.1)
      · rw [sn_symm A.atlas κ x, sn_of a (by rw [a']; exact ne.symm), sn_of a' (by rw [a]; exact ne)]
        exact Face.edge_sound ok.vb (vec _ _) (vec _ _) (swp z y ed.2)
      · exact absurd (a.symm.trans a') ne
    exact ⟨fun _ a ha => key _ (by omega), fun _ a ha => key _ (by omega)⟩
  · rw [eq] at ht
    obtain ⟨⟨⟨x, y⟩, e⟩, -, rfl⟩ := mem_image.mp ht
    obtain ⟨z, q⟩ := pure x y e
    have ts : A.atlas.tile ⟨(x, y), e⟩ = {x, y, z} := by show ({x, y, A.atlas.turn x y} : Finset Label) = _; rw [q.a.next]
    rw [ts]
    obtain ⟨v, g, fv⟩ := face x y z q
    exact g _ Y x y z rfl rfl rfl rfl rfl (sn_of q.b.next (turn_ne r pure q)) ((sn_symm ..).trans (sn_of q.c.next (turn_ne r pure q.rot)))
      (sn_of q.a.next (turn_ne r pure q.rot.rot)) (fun a b c => sn_symm ..) (face_short h07 hY A q) fv

/-- the same for the triangulation or its mirror image -/
theorem tri_boundV (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : Core p m H b) (hT : T = A.atlas ∨ T = flip A.atlas) (vec : ∀ y z, VecP (κ y z))
    (swp : ∀ y z, T.edge y z → edgeOK b (κ y z) (κ z y) = true) (f : Finset Label → ℝ)
    (face : ∀ x y z, T.Tri x y z → ∃ v, GoodV p m (dw x) (dw y) (dw z) (κ y z) (κ z x) (κ x y) v ∧
      f {x, y, z} ≤ (v (long Y y z) (long Y x z) (long Y x y) : ℕ) / 2 ^ 20 - 12) :
    Face.e0 H + ∑ t ∈ T.surface, f t - 2 * Real.pi * ∑ v, ((m : ℝ) / 2 ^ 20 + dw v / 2 ^ 20) ≤ 2 * energy Y := by
  rcases hT with rfl | rfl
  · exact atlas_boundV h07 hY A ok vec swp f face
  · obtain ⟨r, pure, -⟩ := tri_facts h07 hY A (.inl rfl)
    rw [surface_flip r pure]
    refine atlas_boundV (κ := fun y z => κ z y) h07 hY A ok (fun y z => vec z y) (fun y z e => swp z y (r.rev e)) f fun x y z q => ?_
    obtain ⟨v, g, h⟩ := face y x z (tri_flip r q)
    refine ⟨_, g.swap, ?_⟩
    rw [set_yxz x y z, long_symm Y x y]; exact h
theorem tri_short (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = flip A.atlas) {x y z : Label} (q : T.Tri x y z) :
    ¬ (long Y y z = true ∧ long Y x z = true ∧ long Y x y = true) := by
  rcases hT with rfl | rfl
  · exact face_short h07 hY A q
  · obtain ⟨r, pure, -⟩ := tri_facts h07 hY A (.inr rfl)
    have := face_short h07 hY A (x := y) (y := x) (z := z) (tri_flip (T := flip A.atlas) r q)
    rw [long_symm Y y x] at this
    exact fun l => this ⟨l.2.1, l.1, l.2.2⟩
end main

section fit
variable {C : Dat} {p : Pr} {m b : ℕ} {H : List ℕ} {Y : Config} {T : Atlas} {F : ℕ} {φ : ℕ → Label}

/-- a face of the code has a short side -/
theorem lay_short (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = flip A.atlas) (L : Lay T F φ) {x : ℕ} (hx : x < 114) :
    ¬ (lg Y F φ x = true ∧ lg Y F φ (nx x) = true ∧ lg Y F φ (nx (nx x)) = true) := by
  have := tri_short h07 hY A hT (L.tri x hx)
  unfold lg
  rw [nx3, long_symm Y (φ (fv F (nx (nx x)))) (φ (fv F x))]
  exact this

/-- **The inequality of one hull.** `X x` is the vector of the side opposite to the corner `x`, `d v` the weight of the vertex `v`,
and `val i` is a lower bound for the face `i`. -/
theorem fit_boundV (h07 : Known) (hY : minimizes Y) (A : Faceted Y) (ok : Core p m H b) (hT : T = A.atlas ∨ T = flip A.atlas) (D : Darts F) (L : Lay T F φ)
    (X d : ℕ → ℕ) (vec : ∀ x < 114, VecP (X x))
    (op : ∀ x < 114, ∀ x' < 114, fv F (nx x) = fv F (nx (nx x')) → fv F (nx (nx x)) = fv F (nx x') → edgeOK b (X x) (X x') = true) (val : ℕ → ℝ)
    (hv : ∀ i < 38, ∃ v, GoodV p m (d (fv F (3 * i))) (d (fv F (3 * i + 1))) (d (fv F (3 * i + 2))) (X (3 * i)) (X (3 * i + 1)) (X (3 * i + 2)) v ∧
        val i ≤ (v (lg Y F φ (3 * i)) (lg Y F φ (3 * i + 1)) (lg Y F φ (3 * i + 2)) : ℕ) / 2 ^ 20 - 12) :
      Face.e0 H + ∑ i ∈ range 38, val i - 2 * Real.pi * ∑ v ∈ range 21, ((m : ℝ) / 2 ^ 20 + d (v + 1) / 2 ^ 20) ≤ 2 * energy Y := by
  have inj := L.inj
  have card : ((Finset.Icc 1 21).image φ) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn fun x hx y hy e => by
      have hx := Finset.mem_Icc.mp hx; have hy := Finset.mem_Icc.mp hy
      exact inj x y hx.1 hx.2 hy.1 hy.2 e]
    simp
  have ex (p : Label) : ∃ v, 1 ≤ v ∧ v ≤ 21 ∧ φ v = p := by
    have := mem_univ p; rw [← card] at this
    obtain ⟨v, h, e⟩ := mem_image.mp this
    exact ⟨v, (Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2, e⟩
  choose ψ p1 p2 p3 using ex
  have back (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 21) : ψ (φ v) = v := inj _ _ (p1 _) (p2 _) h1 h2 (p3 _)
  have bk (y : ℕ) (hy : y < 114) : ψ (φ (fv F y)) = fv F y := back _ (D.1 y hy).1 (D.1 y hy).2.1
  let f : Finset Label → ℝ := fun t => if h : ∃ i < 38, fc F φ i = t then val h.choose else 0
  have face3 : ∀ y < 114, ∃ v, GoodV p m (d (fv F y)) (d (fv F (nx y))) (d (fv F (nx (nx y)))) (X y) (X (nx y)) (X (nx (nx y))) v ∧
      val (y / 3) ≤ (v (lg Y F φ y) (lg Y F φ (nx y)) (lg Y F φ (nx (nx y))) : ℕ) / 2 ^ 20 - 12 := by
    intro y hy
    obtain ⟨v, g, h⟩ := hv (y / 3) (by omega)
    have : y = 3 * (y / 3) ∨ y = 3 * (y / 3) + 1 ∨ y = 3 * (y / 3) + 2 := by omega
    generalize y / 3 = i at *
    rcases this with rfl | rfl | rfl
    · rw [nx_0, nx_1]; exact ⟨v, g, h⟩
    · rw [nx_1, nx_2]; exact ⟨_, g.rot, h⟩
    · rw [nx_2, nx_0]; exact ⟨_, g.rot.rot, h⟩
  obtain ⟨r, pure, cnt⟩ : T.Regular ∧ T.Pure ∧ Fintype.card (Ends T) = 114 := tri_facts h07 hY A hT
  have fcv (i : ℕ) (hi : i < 38) : f (fc F φ i) = val i := by
    have h : ∃ j < 38, fc F φ j = fc F φ i := ⟨i, hi, rfl⟩
    show (if h : ∃ j < 38, fc F φ j = fc F φ i then val h.choose else 0) = _
    rw [dif_pos h]; congr 1
    exact fc_inj L D r pure cnt (mem_range.mpr h.choose_spec.1) (mem_range.mpr hi) h.choose_spec.2
  -- the number of the side behind the dart `p q`
  let κ : Label → Label → ℕ := fun p q => if h : ∃ y < 114, φ (fv F (nx y)) = p ∧ φ (fv F (nx (nx y))) = q then X h.choose else X 0
  have κs (p q : Label) : VecP (κ p q) := by
    by_cases h : ∃ y < 114, φ (fv F (nx y)) = p ∧ φ (fv F (nx (nx y))) = q
    · have e : κ p q = X h.choose := dif_pos h
      rw [e]; exact vec _ h.choose_spec.1
    · have e : κ p q = X 0 := dif_neg h
      rw [e]; exact vec 0 (by norm_num)
  have same (y y' : ℕ) (hy : y < 114) (hy' : y' < 114) (e1 : φ (fv F (nx y)) = φ (fv F (nx y'))) (e2 : φ (fv F (nx (nx y))) = φ (fv F (nx (nx y')))) : y = y' := by
    have a := D.1 _ (nx_lt hy); have a' := D.1 _ (nx_lt hy')
    have b := D.1 _ (nx_lt (nx_lt hy)); have b' := D.1 _ (nx_lt (nx_lt hy'))
    exact nx_inj (D.2 _ (nx_lt hy) _ (nx_lt hy') (inj _ _ a.1 a.2.1 a'.1 a'.2.1 e1) (inj _ _ b.1 b.2.1 b'.1 b'.2.1 e2))
  have κe (y : ℕ) (hy : y < 114) : κ (φ (fv F (nx y))) (φ (fv F (nx (nx y)))) = X y := by
    have h : ∃ y' < 114, φ (fv F (nx y')) = φ (fv F (nx y)) ∧ φ (fv F (nx (nx y'))) = φ (fv F (nx (nx y))) := ⟨y, hy, rfl, rfl⟩
    have e : κ (φ (fv F (nx y))) (φ (fv F (nx (nx y)))) = X h.choose := dif_pos h
    rw [e]; congr 1
    exact same _ _ h.choose_spec.1 hy h.choose_spec.2.1 h.choose_spec.2.2
  have dart (x y : Label) (e : T.edge x y) : ∃ y0 < 114, φ (fv F (nx y0)) = x ∧ φ (fv F (nx (nx y0))) = y := by
    obtain ⟨y0, h⟩ := dt_surj L D cnt ⟨(x, y), e⟩
    have h := Subtype.ext_iff.mp h
    refine ⟨nx (nx y0), nx_lt (nx_lt y0.2), ?_, ?_⟩
    · rw [nx3]; exact congrArg Prod.fst h
    · rw [nx3]; exact congrArg Prod.snd h
  have key := tri_boundV (T := T) (κ := κ) (dw := fun p => d (ψ p)) h07 hY A ok hT κs (fun y z e => by
      obtain ⟨y0, h0, rfl, rfl⟩ := dart y z e
      obtain ⟨y1, h1, e1, e2⟩ := dart _ _ (r.rev e)
      have := κe y1 h1
      rw [e1, e2] at this
      rw [this, κe y0 h0]
      have a := D.1 _ (nx_lt h0); have a' := D.1 _ (nx_lt h1)
      have b := D.1 _ (nx_lt (nx_lt h0)); have b' := D.1 _ (nx_lt (nx_lt h1))
      exact op y0 h0 y1 h1 (inj _ _ a.1 a.2.1 b'.1 b'.2.1 e2.symm) (inj _ _ b.1 b.2.1 a'.1 a'.2.1 e1.symm)) f fun x y z t => by
    obtain ⟨y0, e⟩ := dt_surj L D cnt ⟨(x, y), t.a.edge⟩
    have h := Subtype.ext_iff.mp e
    have e1 : φ (fv F y0) = x := congrArg Prod.fst h
    have e2 : φ (fv F (nx y0)) = y := congrArg Prod.snd h
    have e3 : φ (fv F (nx (nx y0))) = z := by rw [← t.a.next, ← e1, ← e2]; exact (L.tri y0 y0.2).a.next.symm
    subst e1 e2 e3
    obtain ⟨v, g, h⟩ := face3 y0 y0.2
    have n0 := κe y0 y0.2
    have n1 := κe _ (nx_lt y0.2)
    have n2 := κe _ (nx_lt (nx_lt y0.2))
    rw [nx3] at n1 n2
    refine ⟨v, by rw [n0, n1, n2, bk y0 y0.2, bk _ (nx_lt y0.2), bk _ (nx_lt (nx_lt y0.2))]; exact g, ?_⟩
    have s : ({φ (fv F y0), φ (fv F (nx y0)), φ (fv F (nx (nx y0)))} : Finset Label) = fc F φ (y0 / 3) := by
      rw [← fc_dt L y0]; show _ = ({φ (fv F y0), φ (fv F (nx y0)), T.turn (φ (fv F y0)) (φ (fv F (nx y0)))} : Finset Label)
      rw [(L.tri y0 y0.2).a.next]
    rw [s, fcv _ (by omega)]
    have l1 : lg Y F φ (nx y0) = long Y (φ (fv F y0)) (φ (fv F (nx (nx y0)))) := by unfold lg; rw [nx3, long_symm]
    have l2 : lg Y F φ (nx (nx y0)) = long Y (φ (fv F y0)) (φ (fv F (nx y0))) := by unfold lg; rw [nx3]
    rw [← l1, ← l2]; exact h
  rw [surface_eq L D cnt, sum_image (fc_inj L D r pure cnt), sum_congr rfl fun i hi => fcv i (mem_range.mp hi)] at key
  have w : ∑ p, ((m : ℝ) / 2 ^ 20 + d (ψ p) / 2 ^ 20) = ∑ v ∈ range 21, ((m : ℝ) / 2 ^ 20 + d (v + 1) / 2 ^ 20) := by
    refine sum_nbij' (fun p => ψ p - 1) (fun v => φ (v + 1)) (fun p _ => mem_range.mpr ?_) (fun _ _ => mem_univ _) (fun p _ => ?_) (fun v hv => ?_) (fun p _ => ?_)
    · have := p1 p; have := p2 p; omega
    · show φ (ψ p - 1 + 1) = p
      rw [Nat.sub_add_cancel (p1 p), p3]
    · show ψ (φ (v + 1)) - 1 = v
      rw [back _ (by omega) (by have := mem_range.mp hv; omega)]; rfl
    · show _ = (m : ℝ) / 2 ^ 20 + d (ψ p - 1 + 1) / 2 ^ 20
      rw [Nat.sub_add_cancel (p1 p)]
  rw [w] at key; exact key

/-! ### Sixteen vectors -/
/-- number of the corner `x` with the vector `k x` -/
def qk (F : ℕ) (k la : ℕ → ℕ) (x : ℕ) : ℕ := k x + 16 * la (fv F x)
theorem kq_wt (d : ℕ) {k a : ℕ} (h : k < 16) : wt d (k + 16 * a) = wt d (16 * a) := by rw [wt_lab]; congr 2; omega
theorem kq_vx (X : ℕ) {k a : ℕ} (h : k < 16) : vx X (k + 16 * a) = vx X k := by rw [vx_lab]; congr 1; omega
theorem Good.toQ {C : Dat} {k la : ℕ → ℕ} (small : ∀ x, k x < 16) {F x y z : ℕ} {v : Bool → Bool → Bool → ℕ} (h : Good C (qk F k la x) (qk F k la y) (qk F k la z) v) :
    GoodV C.p C.m (wt C.T.d (16 * la (fv F x))) (wt C.T.d (16 * la (fv F y))) (wt C.T.d (16 * la (fv F z))) (vx C.T.X (k x)) (vx C.T.X (k y)) (vx C.T.X (k z)) v := by
  have h := h.toV
  unfold qk at h
  rw [kq_wt _ (small x), kq_wt _ (small y), kq_wt _ (small z), kq_vx _ (small x), kq_vx _ (small y), kq_vx _ (small z)] at h
  exact h
theorem Dat.OK.vec {C : Dat} (ok : C.OK) {k : ℕ} (h : k < 16) : VecP (Cls.vx C.T.X k) := by
  have := ok.vx (k % 4) (by omega) (k / 4) (by omega)
  rwa [show k % 4 + 4 * (k / 4) = k by omega] at this
theorem Dat.OK.pair {C : Dat} (ok : C.OK) {k : ℕ} (h : k < 16) : edgeOK C.b (Cls.vx C.T.X k) (Cls.vx C.T.X (sw k)) = true := by
  have := ok.edge (k % 4) (by omega) (k / 4) (by omega)
  rwa [show k % 4 + 4 * (k / 4) = k by omega] at this
end fit
end T21.HC1
