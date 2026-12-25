import T21.FanPlane
import T21.HullCliqueTile
import T21.PhysicalPairedFace

/-! Statements at an edge of the hull: A14, A23, A24. -/

namespace T21
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- S19 is the cap itself. -/
theorem Fan.cap_of_S19 (h19 : S19) {Y : Config} (hy : minimizes Y) : Cap Y cap% := h19 Y hy

theorem chord_sq {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) : chord Y i j ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by
  rw [chord, norm_sub_sq_real, hy, hy]; ring

theorem side_eq (Y : Config) (i j k : Label) : side Y i j k = PhysicalFace.oriented (Y i) (Y j) (Y k) := by
  simp [side, PhysicalFace.oriented, Matrix.det_fin_three]; ring

theorem S14_of (h07 : S07) (h19 : S19) (h15 : S15) : S14 := by
  intro Y hy A i
  have := A.lower_degree hy.1 (by norm_num) (Fan.cap_of_S19 h19 hy) (h15 Y hy A) i
  rwa [A.nbr_eq] at this

theorem mem_common {Y : Config} {i j k : Label} : k ∈ common Y i j ↔ Contact Y i k ∧ Contact Y j k := by
  classical simp [common]

/-- The neighbours of a vertex form one cycle: a property that passes along the faces at `i` holds for all of them. -/
theorem link_closed {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y cap%) (fac : faces A.mask ⊆ A.tiles)
    (i : Label) (P : Label → Prop) (step : ∀ x y, triangle A.mask i x y → P x → P y) {x : Label} (hx : A.Edge i x)
    (px : P x) : ∀ y, A.Edge i y → P y := by
  intro y hy'
  have s := A.mask_sym
  refine A.local_cycle hy (by norm_num) cap fac i P (fun z hz pz => ?_) x ((s x i).trans hx) px y ((s y i).trans hy')
  have t := (A.next_spec (A.positive_exists hy (by norm_num) cap fac hz)).1
  exact step z _ ⟨t.1.symm, t.2.2.1.symm, t.2.1.symm, (s _ _).trans t.2.2.2.1, (s _ _).trans t.2.2.2.2.2, (s _ _).trans t.2.2.2.2.1⟩ pz

/-- The two ends of a hull edge are close when the hull contains a large ball. -/
theorem edge_inner {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y cap%) (fac : faces A.mask ⊆ A.tiles)
    {h : ℝ} (h0 : 0 ≤ h) (top : Cap Y h) {i j : Label} (e : A.Edge i j) : 2 * h ^ 2 - 1 < ⟪Y i, Y j⟫ := by
  have two := A.two_incident hy (by norm_num) cap fac i j e
  obtain ⟨k, hk⟩ := card_pos.mp (by rw [two]; norm_num : 0 < (univ.filter fun z => triangle A.mask i j z).card)
  have t := fac (triangle_in_faces A.mask_sym (mem_filter.mp hk).2)
  obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane top t
  exact edge_product_of_support hn (hy.2 i) (hy.2 j) h0 (hs.trans_eq (on i (by simp)).symm) (hs.trans_eq (on j (by simp)).symm)

/-- Distinct corners of a tile. -/
theorem tile_ne {Y : Config} (A : Faceted Y) {i j k : Label} (t : {i, j, k} ∈ A.tiles) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have c := A.tile_card t
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := card_le_two (a := i) (b := k); simp at c; omega
  · have := card_le_two (a := i) (b := j)
    rw [show ({i, j, i} : Finset Label) = {i, j} by ext; simp; tauto] at c; omega
  · have := card_le_two (a := i) (b := j); simp at c; omega

theorem S23_of (h07 : S07) (h19 : S19) : S23 := by
  intro Y hy A i j k l kl t1 t2
  have cap := Fan.cap_of_S19 h19 hy
  have un := hy.1.2
  obtain ⟨ij, ik, jk⟩ := tile_ne A t1
  obtain ⟨-, il, jl⟩ := tile_ne A t2
  obtain ⟨n, s, hn, hs, on, le⟩ := A.tile_plane cap t1
  have ni := on i (by simp); have nj := on j (by simp); have nk := on k (by simp)
  have s0 : 0 < s := by linarith
  have opp := A.opposite_sides hy.1 (by norm_num) cap t1 t2 ij ik jk il jl kl
  change PhysicalFace.oriented (Y i) (Y j) (Y k) * PhysicalFace.oriented (Y i) (Y j) (Y l) < 0 at opp
  have ab : -1 < ⟪Y i, Y j⟫ := by
    have := edge_product_of_support hn (un i) (un j) (h := cap%) (by norm_num) (hs.trans_eq ni.symm) (hs.trans_eq nj.symm)
    norm_num at this ⊢; linarith
  have lt (a b : Label) (h : a ≠ b) := exposed_by_label hy.1 h
  constructor
  · have c := PhysicalFace.paired_chi (Y i) (Y j) (Y k) (Y l) n (un i) (un j) (un k) (un l) s0 ni nj nk (le l) ab
      (lt i k ik) (lt j k jk) (lt i l il) (lt j l jl) opp
    have form (m : Label) (im : i ≠ m) (jm : j ≠ m) :
        corner Y i j m = 2 * TwoFace.chi ⟪Y i, Y j⟫ ⟪Y i, Y m⟫ ⟪Y j, Y m⟫ := by
      have p (a : Label) (am : a ≠ m) : chord Y a m = Real.sqrt 2 * Real.sqrt (1 - ⟪Y a, Y m⟫) := by
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (show 0 ≤ chord Y a m from norm_nonneg _), chord_sq un]
        congr 1; ring
      have q (a : Label) (am : a ≠ m) : 0 < Real.sqrt (1 - ⟪Y a, Y m⟫) := Real.sqrt_pos.mpr (by linarith [lt a m am])
      have qi := q i im; have qj := q j jm
      rw [corner, chord_sq un, chord_sq un, chord_sq un, TwoFace.chi, p i im, p j jm]
      have : Real.sqrt 2 * Real.sqrt (1 - ⟪Y i, Y m⟫) * (Real.sqrt 2 * Real.sqrt (1 - ⟪Y j, Y m⟫)) =
          2 * (Real.sqrt (1 - ⟪Y i, Y m⟫) * Real.sqrt (1 - ⟪Y j, Y m⟫)) := by
        have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        linear_combination (Real.sqrt (1 - ⟪Y i, Y m⟫) * Real.sqrt (1 - ⟪Y j, Y m⟫)) * this
      rw [this]; field_simp; ring
    rw [form k ik jk, form l il jl]; linarith
  · have c := PhysicalFace.normal_comparison (Y i) (Y j) (Y k) (Y l) n (un i) (un j) s0 ni nj nk (le l) ab opp
    have form (m : Label) : chord Y i j ^ 2 - chord Y i m ^ 2 - chord Y j m ^ 2 =
        -2 * PhysicalFace.chordNumerator (Y i) (Y j) (Y m) := by
      rw [chord_sq un, chord_sq un, chord_sq un, PhysicalFace.chordNumerator]; ring
    rw [form, form, side_eq, side_eq, mul_div_assoc, mul_div_assoc]; linarith

theorem quadrilateral {Y : Config} (i j k l : Label) :
    chord Y i j ^ 2 + chord Y k l ^ 2 ≤ chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2 := by
  have h := real_inner_self_nonneg (x := Y i + Y j - Y k - Y l)
  simp only [chord, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at h ⊢
  rw [real_inner_comm (Y i) (Y j), real_inner_comm (Y i) (Y k), real_inner_comm (Y i) (Y l), real_inner_comm (Y j) (Y k),
    real_inner_comm (Y j) (Y l), real_inner_comm (Y k) (Y l)] at *
  linarith

theorem S24a_of (h07 : S07) (h19 : S19) (h15 : S15) : S24a := by
  intro Y hy A i j k l kl t1 t2
  refine ⟨fun e => ?_, quadrilateral i j k l⟩
  have cap := Fan.cap_of_S19 h19 hy
  have fac := h15 Y hy A
  obtain ⟨ij, ik, jk⟩ := tile_ne A t1
  obtain ⟨-, il, jl⟩ := tile_ne A t2
  have T1 := A.tile_triangle ij ik jk t1
  have T2 := A.tile_triangle ij il jl t2
  have s := A.mask_sym
  -- the vertex `i` would have the three neighbours `j k l` only
  have t3 : {i, k, l} ∈ A.tiles := fac (triangle_in_faces s ⟨ik, kl, il.symm, (s i k).trans T1.2.2.2.2.2, e, T2.2.2.2.2.2⟩)
  have two (a b : Label) (h : adjacent A.mask a b = true) := A.two_incident hy.1 (by norm_num) cap fac a b h
  have full (a b c d : Label) (ab : adjacent A.mask a b = true) (c1 : triangle A.mask a b c) (d1 : triangle A.mask a b d)
      (cd : c ≠ d) (x : Label) (hx : triangle A.mask a b x) : x = c ∨ x = d := by
    have h2 := two a b ab
    have sub : ({c, d} : Finset Label) ⊆ univ.filter fun z => triangle A.mask a b z := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [c1, d1]
    have eq := eq_of_subset_of_card_le sub (by rw [h2, card_pair cd])
    have : x ∈ ({c, d} : Finset Label) := eq ▸ mem_filter.mpr ⟨mem_univ _, hx⟩
    simpa using this
  have T3 := A.tile_triangle ik il kl t3
  have rot {a b c : Label} (h : triangle A.mask a b c) : triangle A.mask a c b :=
    ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm, (s _ _).trans h.2.2.2.2.2, (s _ _).trans h.2.2.2.2.1, (s _ _).trans h.2.2.2.1⟩
  have all := link_closed A hy.1 cap fac i (fun x => x = j ∨ x = k ∨ x = l) (by
    rintro x y t (rfl | rfl | rfl)
    · rcases full i x k l t.2.2.2.1 T1 T2 kl y t with e | e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · rcases full i x j l t.2.2.2.1 (rot T1) T3 jl y t with e | e
      · exact .inl e
      · exact .inr (.inr e)
    · rcases full i x j k t.2.2.2.1 (rot T2) (rot T3) jk y t with e | e
      · exact .inl e
      · exact .inr (.inl e)) T1.2.2.2.1 (.inl rfl)
  have small := S14_of h07 h19 h15 Y hy A i
  have sub : A.neighbors i ⊆ {j, k, l} := by
    intro x hx
    have := all x ((A.neighbor_iff ..).mp hx)
    simpa using this
  have := (card_le_card sub).trans card_le_three
  change 4 ≤ (A.neighbors i).card at small
  omega

end
end T21
