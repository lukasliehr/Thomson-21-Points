import T21.OnePieceE
import Mathlib.Combinatorics.Colex

/-! # The faces of a hull and the hypotheses of the one-hull inequality -/
noncomputable section
namespace T21.One
open Finset T21.Face T21.Face.K T21.One.K CaseGeometry

theorem lb27_val (i : Label) : lb27 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem val_lb27 {n : ℕ} (h : n < 21) : (lb27 n).val = n := Nat.mod_eq_of_lt h
theorem bd_anti {k k' : ℕ} (h : k ≤ k') : bd k' ≤ bd k := by
  have h : (k : ℝ) ≤ k' := by exact_mod_cast h
  have : (9223372036854775808 - (k' : ℝ)) / 2 ^ 50 ≤ (9223372036854775808 - k) / 2 ^ 50 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold bd; linarith

/-- the number of a set of labels -/
def cd (τ : Equiv.Perm Label) (s : Finset Label) : ℕ := ∑ v ∈ s, 2 ^ (τ v).val
theorem cd_inj (τ : Equiv.Perm Label) : Function.Injective (cd τ) := by
  intro s t h
  have inj : Function.Injective fun v : Label => (τ v).val := fun a b h => τ.injective (Fin.ext h)
  have e : ∀ s : Finset Label, cd τ s = ∑ i ∈ s.image (fun v => (τ v).val), 2 ^ i := fun s => (sum_image (fun a _ b _ h => inj h)).symm
  rw [e, e] at h
  exact image_injective inj (geomSum_injective (n := 2) le_rfl h)
theorem cd_three (τ : Equiv.Perm Label) {a b c : Label} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    cd τ {a, b, c} = 2 ^ (τ a).val + (2 ^ (τ b).val + 2 ^ (τ c).val) := by
  unfold cd; rw [sum_insert (by simp [h.1, h.2.1]), sum_pair h.2.2]

/-- the corners of face `i` -/
def fx (R : RW) (i : ℕ) : Label := lb27 (R.fs.getD i f00).x
def fy (R : RW) (i : ℕ) : Label := lb27 (R.fs.getD i f00).y
def fz (R : RW) (i : ℕ) : Label := lb27 (R.fs.getD i f00).z
def Tt (R : RW) (τ : Equiv.Perm Label) (i : ℕ) : Finset Label := {τ.symm (fx R i), τ.symm (fy R i), τ.symm (fz R i)}

section
variable {R : RW} {t : List ℕ} {P : PC} {w X : ℕ} {Y : Config} {A : Faceted Y} {τ : Equiv.Perm Label}

theorem mkCtx {σ : Equiv.Perm Label} (hw : w = 2 ^ 3904) (rf : RowF R) (pf : PcF R t P w X) (fit : Fits R A σ) (cl : Cells R P.st Y σ) :
    Ctx R t P w X A σ.symm := by
  have adj : ∀ x y, adjacent A.mask x y = ad R (σ.symm x) (σ.symm y) := fun x y => by
    have := fit (σ.symm x) (σ.symm y)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this
  have sy : ∀ i j : Label, ad R i j = ad R j i := fun i j => by rw [← fit i j, ← fit j i, A.mask_sym]
  refine ⟨hw, rf, pf, adj, fun y z e => ?_⟩
  have ne : σ.symm y ≠ σ.symm z := fun h => (((A.edge y z).mp e).1) (σ.symm.injective h)
  obtain ⟨k, a, b, -⟩ := edge_info rf sy ne ((adj y z).symm.trans e)
  have C := cl _ k
  change Cell _ Y (σ (lb27 (eg R (σ.symm y) (σ.symm z)).y)) (σ (lb27 (eg R (σ.symm y) (σ.symm z)).z)) at C
  rw [a, b, lb27_val, lb27_val] at C
  rcases le_total (σ.symm y) (σ.symm z) with l | l
  · rw [min_eq_left l, max_eq_right l, σ.apply_symm_apply, σ.apply_symm_apply] at C; exact C
  · rw [min_eq_right l, max_eq_left l, σ.apply_symm_apply, σ.apply_symm_apply] at C; exact C.symm

theorem Ctx.vals (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 38) :
    (fx R i).val = (R.fs.getD i f00).x ∧ (fy R i).val = (R.fs.getD i f00).y ∧ (fz R i).val = (R.fs.getD i f00).z := by
  obtain ⟨⟨a, b, d⟩, -⟩ := c.rf.ff i hi
  exact ⟨val_lb27 a, val_lb27 b, val_lb27 d⟩
/-- The corners of a face are different and joined by edges. -/
theorem Ctx.eds (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 38) :
    (τ.symm (fx R i) ≠ τ.symm (fy R i) ∧ τ.symm (fx R i) ≠ τ.symm (fz R i) ∧ τ.symm (fy R i) ≠ τ.symm (fz R i)) ∧
      A.Edge (τ.symm (fy R i)) (τ.symm (fz R i)) ∧ A.Edge (τ.symm (fx R i)) (τ.symm (fz R i)) ∧ A.Edge (τ.symm (fx R i)) (τ.symm (fy R i)) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  obtain ⟨-, ⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩, -⟩ := c.rf.ff i hi
  have E : ∀ {a b : Label}, ad R a b = true → A.Edge (τ.symm a) (τ.symm b) := fun {a b} h => by
    show adjacent A.mask _ _ = true
    rw [c.adj, τ.apply_symm_apply, τ.apply_symm_apply]; exact h
  have N : ∀ {a b : Label}, a.val ≠ b.val → τ.symm a ≠ τ.symm b := fun {a b} h e => h (congrArg Fin.val (τ.symm.injective e))
  exact ⟨⟨N (by rw [v1, v2]; exact n1), N (by rw [v1, v3]; exact n2), N (by rw [v2, v3]; exact n3)⟩,
    E (by rw [v2, v3]; exact g3), E (by rw [v1, v3]; exact g2), E (by rw [v1, v2]; exact g1)⟩
theorem Ctx.tile (c : Ctx R t P w X A τ) (h15 : S15) (hY : minimizes Y) {i : ℕ} (hi : i < 38) : Tt R τ i ∈ A.tiles := by
  obtain ⟨⟨n1, n2, n3⟩, e1, e2, e3⟩ := c.eds hi
  exact h15 Y hY A (triangle_in_faces A.mask_sym ⟨n1, n3, n2.symm, e3, e1, (A.mask_sym ..).trans e2⟩)
theorem Ctx.cd_Tt (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 38) : cd τ (Tt R τ i) = cod (R.fs.getD i f00) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  unfold Tt
  rw [cd_three τ (c.eds hi).1, τ.apply_symm_apply, τ.apply_symm_apply, τ.apply_symm_apply, v1, v2, v3]
  rfl
theorem Ctx.Tt_inj (c : Ctx R t P w X A τ) {i j : ℕ} (hi : i < 38) (hj : j < 38) (h : Tt R τ i = Tt R τ j) : i = j :=
  c.rf.dd i hi j hj (by rw [← c.cd_Tt hi, ← c.cd_Tt hj, h])
theorem Ctx.cover (c : Ctx R t P w X A τ) {s : Finset Label} (hs : s ∈ A.tiles) : ∃ i < 38, Tt R τ i = s := by
  obtain ⟨a, b, d, -, -, -, rfl⟩ := card_eq_three.mp (A.tile_card hs)
  obtain ⟨n1, n2, n3⟩ := tile_ne A hs
  have tr := A.tile_triangle n1 n2 n3 hs
  have e : A.Edge b d := tr.2.2.2.2.1
  obtain ⟨k, y, z, I⟩ := c.info e
  have ia := I a tr.2.2.2.1 ((A.mask_sym ..).trans tr.2.2.2.2.2)
  obtain ⟨-, f, f'⟩ := c.rf.ee _ k
  have key : ∀ x0, (τ a).val = x0 → (∃ i < 38, cod (R.fs.getD i f00) = cod ⟨x0, (eg R (τ b) (τ d)).y, (eg R (τ b) (τ d)).z, 0, 0, 0⟩) →
      ∃ i < 38, Tt R τ i = {a, b, d} := by
    rintro _ rfl ⟨i, hi, h⟩
    refine ⟨i, hi, cd_inj τ ?_⟩
    rw [c.cd_Tt hi, cd_three τ ⟨n1, n2, n3⟩, h]
    change 2 ^ (τ a).val + (2 ^ (eg R (τ b) (τ d)).y + 2 ^ (eg R (τ b) (τ d)).z) = _
    rw [y, z]
    rcases le_total (τ b) (τ d) with l | l
    · rw [min_eq_left l, max_eq_right l]
    · rw [min_eq_right l, max_eq_left l, Nat.add_comm (2 ^ (τ d).val)]
  exact ia.elim (fun h => key _ h f) (fun h => key _ h f')

/-! ### Cells and places -/
theorem Ctx.short (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : noL (sta P.st (ixx R (τ y) (τ z))) = true) : chord Y y z ≤ con% := by
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, -⟩
  · exact g
  · exact absurd g (not_lt.mpr (noL_t h))
theorem Ctx.isS (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : chord Y y z ≤ con%) : noS (sta P.st (ixx R (τ y) (τ z))) = false := by
  rcases c.cell y z e with ⟨-, g, -⟩ | ⟨g, -⟩
  · exact noS_f g
  · exact absurd h (not_le.mpr g)
theorem Ctx.isL (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : con% < chord Y y z) : noL (sta P.st (ixx R (τ y) (τ z))) = false := by
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, -⟩
  · exact absurd h (not_lt.mpr g)
  · exact noL_f g
theorem plc_ix {i j : Label} {x m : ℕ} (h : Plc R.es x i.val j.val m) : ixx R i j = m / 2 := by
  have q := mm_pair (i := i) (j := j) (.inl ⟨rfl, rfl⟩)
  unfold ixx; rw [q.1, q.2]; exact h.1
theorem Ctx.place (c : Ctx R t P w X A τ) {x y z : Label} (e : A.Edge y z) {m : ℕ} (h : Plc R.es (τ x).val (τ y).val (τ z).val m) :
    blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1) = blk w X m := by
  have k := plc_ix h
  have ne : (eg R (τ y) (τ z)).x ≠ (eg R (τ y) (τ z)).x' := (c.rf.ee _ (c.info e).1).1
  have h2 := h.2
  have E : R.es.getD (m / 2) e00 = eg R (τ y) (τ z) := by unfold eg; rw [k]
  rw [E] at h2
  congr 1
  rcases Nat.mod_two_eq_zero_or_one m with q | q
  · rw [q, if_pos rfl] at h2
    rw [if_pos h2, k]; omega
  · rw [q, if_neg (by norm_num)] at h2
    rw [if_neg (by rw [h2]; exact ne.symm), k]; omega

/-- What `RowF.ff` says about a face, for any order of its sides. -/
def FrOK (R : RW) (F : Fr) : Prop := (F.x < 21 ∧ F.y < 21 ∧ F.z < 21) ∧ (F.x ≠ F.y ∧ F.x ≠ F.z ∧ F.y ≠ F.z) ∧
  (ad R F.x F.y = true ∧ ad R F.x F.z = true ∧ ad R F.y F.z = true) ∧ Plc R.es F.x F.y F.z F.ex ∧ Plc R.es F.y F.x F.z F.ey ∧ Plc R.es F.z F.x F.y F.ez
theorem Plc.symm {E : List Ed} {x y z c : ℕ} (h : Plc E x y z c) : Plc E x z y c := by
  unfold Plc at h ⊢; rwa [min_comm z, max_comm z]
theorem Ctx.turn (c : Ctx R t P w X A τ) {F : Fr} (h : FrOK R F) : FrOK R (rt1 F) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩, p1, p2, p3⟩ := h
  have sy : ∀ {a b : ℕ}, a < 21 → b < 21 → ad R a b = true → ad R b a = true := fun {a b} ha hb h => by
    have := c.sy (⟨a, ha⟩ : Label) (⟨b, hb⟩ : Label); exact this.symm.trans h
  exact ⟨⟨a2, a3, a1⟩, ⟨n3, n1.symm, n2.symm⟩, ⟨g3, sy a1 a2 g1, sy a1 a3 g2⟩, p2.symm, p3.symm, p1⟩

/-- the corners of a face, as labels of the minimizer -/
def cx (τ : Equiv.Perm Label) (F : Fr) : Label := τ.symm (lb27 F.x)
def cy (τ : Equiv.Perm Label) (F : Fr) : Label := τ.symm (lb27 F.y)
def cz (τ : Equiv.Perm Label) (F : Fr) : Label := τ.symm (lb27 F.z)
/-- The data of a face with any order of its sides belong to it, and the box allows what the chords are. -/
theorem Ctx.look (c : Ctx R t P w X A τ) {F : Fr} (h : FrOK R F) (f : Finset Label → ℝ) :
    (∀ k k', (mkC R P w X τ f).Fits (fa w X P.d F k k') (cx τ F) (cy τ F) (cz τ F)) ∧
    ((chord Y (cy τ F) (cz τ F) ≤ con% → cS P.st F.ex = true) ∧ (con% < chord Y (cy τ F) (cz τ F) → cL P.st F.ex = true)) ∧
    ((chord Y (cx τ F) (cz τ F) ≤ con% → cS P.st F.ey = true) ∧ (con% < chord Y (cx τ F) (cz τ F) → cL P.st F.ey = true)) ∧
    ((chord Y (cx τ F) (cy τ F) ≤ con% → cS P.st F.ez = true) ∧ (con% < chord Y (cx τ F) (cy τ F) → cL P.st F.ez = true)) := by
  obtain ⟨⟨a1, a2, a3⟩, -, ⟨g1, g2, g3⟩, p1, p2, p3⟩ := h
  have v1 := val_lb27 a1
  have v2 := val_lb27 a2
  have v3 := val_lb27 a3
  have T := fun a : Label => τ.apply_symm_apply a
  have E : ∀ {a b : Label}, ad R a b = true → A.Edge (τ.symm a) (τ.symm b) := fun {a b} h => by
    show adjacent A.mask _ _ = true
    rw [c.adj, τ.apply_symm_apply, τ.apply_symm_apply]; exact h
  have e1 : A.Edge (cy τ F) (cz τ F) := E (by rw [v2, v3]; exact g3)
  have e2 : A.Edge (cx τ F) (cz τ F) := E (by rw [v1, v3]; exact g2)
  have e3 : A.Edge (cx τ F) (cy τ F) := E (by rw [v1, v2]; exact g1)
  have q1 : Plc R.es (τ (cx τ F)).val (τ (cy τ F)).val (τ (cz τ F)).val F.ex := by
    unfold cx cy cz; rw [T, T, T, v1, v2, v3]; exact p1
  have q2 : Plc R.es (τ (cy τ F)).val (τ (cx τ F)).val (τ (cz τ F)).val F.ey := by
    unfold cx cy cz; rw [T, T, T, v1, v2, v3]; exact p2
  have q3 : Plc R.es (τ (cz τ F)).val (τ (cx τ F)).val (τ (cy τ F)).val F.ez := by
    unfold cx cy cz; rw [T, T, T, v1, v2, v3]; exact p3
  have key : ∀ {x y z : Label} {m : ℕ}, A.Edge y z → Plc R.es x.val (τ y).val (τ z).val m →
      (chord Y y z ≤ con% → cS P.st m = true) ∧ (con% < chord Y y z → cL P.st m = true) := fun {x y z m} e q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have n := c.isS e h
      rw [plc_ix q] at n
      show (!noS (sta P.st (m / 2))) = true
      rw [n]; rfl
    · have n := c.isL e h
      rw [plc_ix q] at n
      show (!noL (sta P.st (m / 2))) = true
      rw [n]; rfl
  exact ⟨fun k k' => ⟨by show fld P.d F.x = fld P.d (τ (cx τ F)).val; unfold cx; rw [T, v1],
      by show fld P.d F.y = fld P.d (τ (cy τ F)).val; unfold cy; rw [T, v2],
      by show fld P.d F.z = fld P.d (τ (cz τ F)).val; unfold cz; rw [T, v3],
      (c.place e1 q1).symm, (c.place e2 q2).symm, (c.place e3 q3).symm⟩, key e1 q1, key e2 q2, key e3 q3⟩

/-- A face whose first side is long and whose third side is short. -/
theorem Ctx.long (c : Ctx R t P w X A τ) {F : Fr} (h : FrOK R F) {f : Finset Label → ℝ} {k k' : ℕ} (g : uL P.st F = true → GoodL P.p P.m (fa w X P.d F k k'))
    (hM : uM P.st F = true → f {cx τ F, cy τ F, cz τ F} ≤ bd k) (hD : uD P.st F = true → f {cx τ F, cy τ F, cz τ F} ≤ bd k')
    (s1 : con% < chord Y (cy τ F) (cz τ F)) (s3 : chord Y (cx τ F) (cy τ F) ≤ con%) : (mkC R P w X τ f).Checked Y (cx τ F) (cy τ F) (cz τ F) := by
  obtain ⟨fit, a, b, d⟩ := c.look h f
  have a := a.2 s1
  have d := d.1 s3
  have G := g (by unfold uL; rw [a, d]; rfl)
  rcases le_or_gt (chord Y (cx τ F) (cz τ F)) con% with s | s
  · exact .M _ G (fit _ _) (hM (by unfold uM; rw [a, b.1 s, d]; rfl)) s1 s s3
  · exact .D _ G (fit _ _) (hD (by unfold uD; rw [a, b.2 s, d]; rfl)) s1 s s3

/-- Not all sides of a face are long. -/
theorem not_all_long (h16 : S16) (h19 : S19) (hY : minimizes Y) {x y z : Label} (ht : ({x, y, z} : Finset Label) ∈ A.tiles)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) : ¬ (con% < chord Y y z ∧ con% < chord Y z x ∧ con% < chord Y x y) := by
  obtain ⟨n, s, hn, -, on, sup⟩ := A.tile_plane (h19 Y hY) ht
  have := h16 Y hY n s hn sup x y z xy yz zx (on x (by simp)) (on y (by simp)) (on z (by simp))
  rintro ⟨a, b, c⟩
  rcases this with h | h | h
  · exact absurd h (not_lt.mpr c.le)
  · exact absurd h (not_lt.mpr a.le)
  · exact absurd h (not_lt.mpr b.le)

theorem Ctx.checked (c : Ctx R t P w X A τ) (h15 : S15) (h16 : S16) (h19 : S19) (hY : minimizes Y) {f : Finset Label → ℝ} {i : ℕ} (hi : i < 38)
    (hf : f (Tt R τ i) = bd (kk R P i)) : ∃ x y z, Tt R τ i = {x, y, z} ∧ (mkC R P w X τ f).Checked Y x y z := by
  have r0 : FrOK R (R.fs.getD i f00) := c.rf.ff i hi
  have r1 := c.turn r0
  have r2 : FrOK R (rt2 (R.fs.getD i f00)) := c.turn r1
  have t1 : Tt R τ i = {cx τ (rt1 (R.fs.getD i f00)), cy τ (rt1 (R.fs.getD i f00)), cz τ (rt1 (R.fs.getD i f00))} := by
    show ({τ.symm (fx R i), τ.symm (fy R i), τ.symm (fz R i)} : Finset Label) = {τ.symm (fy R i), τ.symm (fz R i), τ.symm (fx R i)}
    ext a; simp only [mem_insert, mem_singleton]; tauto
  have t2 : Tt R τ i = {cx τ (rt2 (R.fs.getD i f00)), cy τ (rt2 (R.fs.getD i f00)), cz τ (rt2 (R.fs.getD i f00))} := by
    show ({τ.symm (fx R i), τ.symm (fy R i), τ.symm (fz R i)} : Finset Label) = {τ.symm (fz R i), τ.symm (fx R i), τ.symm (fy R i)}
    ext a; simp only [mem_insert, mem_singleton]; tauto
  have nl := not_all_long h16 h19 hY (c.tile h15 hY hi) (c.eds hi).1.1 (c.eds hi).1.2.2 (c.eds hi).1.2.1.symm
  have cm : ∀ a b, chord Y a b = chord Y b a := fun a b => norm_sub_rev ..
  have le : ∀ {k}, k ≤ kk R P i → f (Tt R τ i) ≤ bd k := fun h => hf ▸ bd_anti h
  rcases le_or_gt (chord Y (τ.symm (fy R i)) (τ.symm (fz R i))) con% with a | a
  · rcases le_or_gt (chord Y (τ.symm (fz R i)) (τ.symm (fx R i))) con% with b | b
    · rcases le_or_gt (chord Y (τ.symm (fx R i)) (τ.symm (fy R i))) con% with d | d
      · obtain ⟨fit, a', b', d'⟩ := c.look r0 f
        have b0 := (cm _ _).trans_le b
        have u : uS P.st (R.fs.getD i f00) = true := by unfold uS; rw [a'.1 a, b'.1 b0, d'.1 d]; rfl
        exact ⟨_, _, _, rfl, .S _ (c.pf.faS i hi u) (fit _ _) (le (kmx_S u)) a b0 d⟩
      · exact ⟨_, _, _, t2, c.long r2 (c.pf.fa2 i hi) (fun h => t2 ▸ le (kmx_M2 h)) (fun h => t2 ▸ le (kmx_D2 h)) d b⟩
    · exact ⟨_, _, _, t1, c.long r1 (c.pf.fa1 i hi) (fun h => t1 ▸ le (kmx_M1 h)) (fun h => t1 ▸ le (kmx_D1 h)) b a⟩
  · rcases le_or_gt (chord Y (τ.symm (fx R i)) (τ.symm (fy R i))) con% with d | d
    · exact ⟨_, _, _, rfl, c.long r0 (c.pf.fa0 i hi) (fun h => le (kmx_M0 h)) (fun h => le (kmx_D0 h)) a d⟩
    · rcases le_or_gt (chord Y (τ.symm (fz R i)) (τ.symm (fx R i))) con% with b | b
      · exact ⟨_, _, _, t2, c.long r2 (c.pf.fa2 i hi) (fun h => t2 ▸ le (kmx_M2 h)) (fun h => t2 ▸ le (kmx_D2 h)) d b⟩
      · exact absurd ⟨a, b, d⟩ nl

/-! ### The hypotheses of the one-hull inequality -/
theorem Ctx.ok (c : Ctx R t P w X A τ) (h07 : S07) (h15 : S15) (h16 : S16) (h19 : S19) (hY : minimizes Y) {f : Finset Label → ℝ}
    (hf : ∀ i < 38, f (Tt R τ i) = bd (kk R P i)) :
    (mkC R P w X τ f).OKM leg2 Y A (fun y z i => live (sta P.st (ixx R (τ y) (τ z))) (21 + i)) (fun y z i => live (sta P.st (ixx R (τ y) (τ z))) i) where
  lam := c.pf.lam
  Xs x y z := by
    show blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1) =
      blk w X (2 * ixx R (τ z) (τ y) + if (τ x).val = (eg R (τ z) (τ y)).x then 0 else 1)
    rw [ixx_comm R (τ z), eg_comm R (τ z)]
  Hs y z := Hs_symm ..
  Bs y z := by
    constructor
    · show lsB 40 (bS P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)) =
        lsB 40 (bS P.p (la (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val) (lb (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val))
      rw [max_comm (τ z), min_comm (τ z)]
    · show lsB 21 (bL P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)) =
        lsB 21 (bL P.p (la (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val) (lb (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val))
      rw [max_comm (τ z), min_comm (τ z)]
  loc y z e := ⟨Ctx.locS h07 h15 h19 hY c e, Ctx.locL h07 h15 h19 hY c e⟩
  side y z e := by
    refine ⟨fun i hi _ l1 => ?_, fun i hi l0 _ => ?_⟩
    · obtain ⟨g, G⟩ := ((c.ed e).S (noS_f (by have := l1.2; omega))).1
      exact sdS_sound (la_len ..) (lb_len ..) c.pf.fS G hi
    · obtain ⟨g, G⟩ := ((c.ed e).L (noL_f (by have := l0.1; omega))).1
      exact sdL_sound (la_len ..) (lb_len ..) c.pf.fL G hi
  oppS y z x x' xx t1 t2 h := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have O := opp_sound (la_len ..) (lb_len ..) ((c.pf.op _ (c.info e).1).1 (c.isS e h))
    have m := mm_pair q
    show Outer leg2 (pS P.p) (hl (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val))
    rw [m.1, m.2]; exact O
  oppL y z x x' xx t1 t2 h := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have O := opp_sound (la_len ..) (lb_len ..) ((c.pf.op _ (c.info e).1).2 (c.isL e h))
    have m := mm_pair q
    show Outer leg2 (pL P.p) (hl (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val))
    rw [m.1, m.2]; exact O
  far x x' xx ne h := by
    have nad : ad R (τ x) (τ x') = false := by rw [← c.adj]; exact Bool.eq_false_iff.mpr ne
    have u := hY.1.2
    have b2 : chord Y x x' ≤ 2 := (norm_sub_le _ _).trans (by rw [u, u]; norm_num)
    have pr : product Y x x' = 1 - chord Y x x' ^ 2 / 2 := by
      have := chord_sq u x x'
      change chord Y x x' ^ 2 = 2 - 2 * product Y x x' at this
      linarith
    have F : farOK ot (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) = true := by
      rcases lt_or_gt_of_ne (fun h => xx (τ.injective h) : τ x ≠ τ x') with l | l
      · rw [max_eq_right l.le, min_eq_left l.le]; exact c.pf.far _ (τ x').isLt _ l (by rw [c.sy]; exact nad)
      · rw [max_eq_left l.le, min_eq_right l.le]; exact c.pf.far _ (τ x).isLt _ l nad
    show ser leg2 (hl _ _) (product Y x x') ≤ _
    rw [pr]; exact far_sound (la_len ..) (lb_len ..) F ⟨h, b2⟩
  edge y z x x' xx t1 t2 := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have D := c.ed e
    have ne : (eg R (τ y) (τ z)).x ≠ (eg R (τ y) (τ z)).x' := (c.rf.ee _ (c.info e).1).1
    have XX : ∀ a, lane ((mkC R P w X τ f).X x y z) a + lane ((mkC R P w X τ f).X x' y z) a =
        lane (blk w X (2 * ixx R (τ y) (τ z))) a + lane (blk w X (2 * ixx R (τ y) (τ z) + 1)) a := by
      intro a
      show lane (blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1)) a +
        lane (blk w X (2 * ixx R (τ y) (τ z) + if (τ x').val = (eg R (τ y) (τ z)).x then 0 else 1)) a = _
      rcases q with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [if_pos h, if_neg (by rw [h']; exact ne.symm)]; rfl
      · rw [if_neg (by rw [h]; exact ne.symm), if_pos h', Nat.add_comm]; rfl
    refine ⟨fun h a ha l => ?_, fun h a ha l => ?_⟩
    · rw [XX]
      show _ ≤ 2 * (lsB 40 _).getD a 0
      rw [lsB_get ha]; exact (D.S (c.isS e h)).2 a ha l
    · rw [XX]
      show _ ≤ 2 * (lsB 21 _).getD a 0
      rw [lsB_get ha]; exact (D.L (c.isL e h)).2 a ha l
  face s hs := by
    obtain ⟨i, hi, rfl⟩ := c.cover hs
    exact c.checked h15 h16 h19 hY hi (hf i hi)
end
end T21.One
#print axioms T21.One.Ctx.ok
#print axioms T21.One.mkCtx
