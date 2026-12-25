import T21.HullPhysicalAngles
import T21.FaceTile

/-! # Sums over the faces and the edges of the hull

The part of the one-hull inequality that needs no function: every edge lies in two faces, and a pair that is not an edge pays
for at most one edge. -/
noncomputable section
namespace T21.Face
open Finset CaseGeometry

section Count
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ι → ι → Prop} {E : ι → ι → Prop} [∀ x y z, Decidable (T x y z)]
  [∀ x y, Decidable (E x y)] {e : ι → ι → ℝ} {c t : ι → ι → ι → ℝ}

/-- Sum over the two faces at an edge. -/
theorem sum_apex {y z a b : ι} (ab : a ≠ b) (h : ∀ x, T x y z ↔ x = a ∨ x = b) (f : ι → ℝ) :
    (∑ x, if T x y z then f x else 0) = f a + f b := by
  have : ∀ x, (if T x y z then f x else 0) = if x ∈ ({a, b} : Finset ι) then f x else 0 := fun x => by
    simp only [h x, mem_insert, mem_singleton]
  rw [sum_congr rfl fun x _ => this x, sum_ite_mem, univ_inter, sum_pair ab]
theorem sum_none {y z : ι} (h : ∀ x, ¬T x y z) (f : ι → ℝ) : (∑ x, if T x y z then f x else 0) = 0 :=
  sum_eq_zero fun x _ => if_neg (h x)

/-- `T x y z`: `x` is the apex over the edge `y z`. -/
theorem count (hT : ∀ x y z, T x y z → E y z) (hE : ∀ x y, E x y → x ≠ y) (hs : ∀ x y z, T x y z → T x z y)
    (two : ∀ y z, E y z → ∃ a b, a ≠ b ∧ ∀ x, T x y z ↔ x = a ∨ x = b)
    (cs : ∀ x y z, c x y z = c x z y) (h1 : ∀ x x' y z, x ≠ x' → T x y z → T x' y z → t x y z + t x' y z ≤ 0)
    (h2 : ∀ x x' y z, x ≠ x' → T x y z → T x' y z → ¬E x x' ∧ c x y z + c x' y z ≤ 2 * e x x')
    (h3 : ∀ x x' y z y' z', x ≠ x' → T x y z → T x' y z → T x y' z' → T x' y' z' → 0 < c x y z + c x' y z → 0 < c x y' z' + c x' y' z' →
      (y' = y ∧ z' = z) ∨ (y' = z ∧ z' = y))
    (h4 : ∀ x x', x ≠ x' → ¬E x x' → 0 ≤ e x x') :
    (∑ x, ∑ y, ∑ z, if T x y z then e y z + t x y z + c x y z else 0) ≤ 2 * ∑ y, ∑ z, if y ≠ z then e y z else 0 := by
  have rot : ∀ f : ι → ι → ι → ℝ, (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := fun f => by
    rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
  -- the charges, as a sum over pairs of apexes
  have A1 : (∑ x, ∑ y, ∑ z, if T x y z then c x y z else 0) =
      1 / 2 * ∑ x, ∑ x', ∑ y, ∑ z, if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0 := by
    have : (∑ x, ∑ x', ∑ y, ∑ z, if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0) =
        ∑ y, ∑ z, ∑ x, ∑ x', if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0 := by
      calc _ = ∑ x, ∑ y, ∑ z, ∑ x', if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0 := sum_congr rfl fun x _ => rot _
        _ = _ := rot _
    rw [this, rot, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases ed : E y z
    · obtain ⟨a, b, ab, h⟩ := two y z ed
      rw [sum_apex ab h]
      have : ∀ x, (∑ x', if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0) = if T x y z then (c a y z + c b y z) else 0 := fun x => by
        by_cases tx : T x y z
        · rw [if_pos tx]
          have : ∀ x', (if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0) = if T x' y z then (if x ≠ x' then c x y z + c x' y z else 0) else 0 := fun x' => by
            by_cases u : x ≠ x' <;> by_cases v : T x' y z <;> simp [u, v, tx]
          rw [sum_congr rfl fun x' _ => this x', sum_apex ab h]
          rcases (h x).mp tx with rfl | rfl
          · rw [if_neg (not_not.mpr rfl), if_pos ab, zero_add]
          · rw [if_neg (not_not.mpr rfl), if_pos ab.symm, add_zero, add_comm]
        · rw [if_neg tx]; exact sum_eq_zero fun x' _ => if_neg fun h => tx h.2.1
      rw [sum_congr rfl fun x _ => this x, sum_apex ab h]; ring
    · have no : ∀ x, ¬T x y z := fun x h => ed (hT x y z h)
      rw [sum_none no, sum_eq_zero fun x _ => sum_eq_zero fun x' _ => if_neg fun h => no x h.2.1, mul_zero]
  have A2 : ∀ x x', (∑ y, ∑ z, if x ≠ x' ∧ T x y z ∧ T x' y z then c x y z + c x' y z else 0) ≤ if x ≠ x' ∧ ¬E x x' then 4 * e x x' else 0 := by
    intro x x'
    by_cases xx : x ≠ x' ∧ ¬E x x'
    · rw [if_pos xx, ← sum_product']
      have e0 := h4 x x' xx.1 xx.2
      let S : Finset (ι × ι) := univ.filter fun q => (T x q.1 q.2 ∧ T x' q.1 q.2) ∧ 0 < c x q.1 q.2 + c x' q.1 q.2
      have le : (∑ q ∈ (univ ×ˢ univ : Finset (ι × ι)), if x ≠ x' ∧ T x q.1 q.2 ∧ T x' q.1 q.2 then c x q.1 q.2 + c x' q.1 q.2 else 0) ≤ ∑ q ∈ S, 2 * e x x' := by
        rw [univ_product_univ, sum_filter]
        refine sum_le_sum fun q _ => ?_
        by_cases v : T x q.1 q.2 ∧ T x' q.1 q.2
        · rw [if_pos ⟨xx.1, v⟩]
          split_ifs with g
          · exact (h2 x x' q.1 q.2 xx.1 v.1 v.2).2
          · exact not_lt.mp fun p => g ⟨v, p⟩
        · rw [if_neg fun h => v h.2, if_neg fun h => v h.1]
      refine le.trans ?_
      rw [sum_const, nsmul_eq_mul]
      have card : S.card ≤ 2 := by
        rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
        · simp [h]
        · refine (card_le_card (t := {q, (q.2, q.1)}) fun r hr => ?_).trans card_le_two
          have a := (mem_filter.mp hq).2
          have b := (mem_filter.mp hr).2
          rcases h3 x x' q.1 q.2 r.1 r.2 xx.1 a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2 with h | h
          · exact mem_insert.mpr (.inl (Prod.ext h.1 h.2))
          · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext h.1 h.2))
      have card : (S.card : ℝ) ≤ 2 := by exact_mod_cast card
      nlinarith
    · rw [if_neg xx]
      refine le_of_eq (sum_eq_zero fun y _ => sum_eq_zero fun z _ => if_neg fun h => xx ⟨h.1, (h2 x x' y z h.1 h.2.1 h.2.2).1⟩)
  have A3 : (∑ x, ∑ y, ∑ z, if T x y z then c x y z else 0) ≤ 2 * ∑ y, ∑ z, if y ≠ z ∧ ¬E y z then e y z else 0 := by
    rw [A1]
    have := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun x' (_ : x' ∈ univ) => A2 x x'
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (le_of_eq ?_)
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun z _ => by split_ifs <;> ring
  have A4 : (∑ x, ∑ y, ∑ z, if T x y z then e y z + t x y z else 0) ≤ 2 * ∑ y, ∑ z, if E y z then e y z else 0 := by
    rw [rot, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    by_cases ed : E y z
    · obtain ⟨a, b, ab, h⟩ := two y z ed
      rw [sum_apex ab h, if_pos ed]
      have := h1 a b y z ab ((h a).mpr (.inl rfl)) ((h b).mpr (.inr rfl)); linarith
    · rw [sum_none fun x h => ed (hT x y z h), if_neg ed, mul_zero]
  have sp : (∑ x, ∑ y, ∑ z, if T x y z then e y z + t x y z + c x y z else 0) =
      (∑ x, ∑ y, ∑ z, if T x y z then e y z + t x y z else 0) + ∑ x, ∑ y, ∑ z, if T x y z then c x y z else 0 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by split_ifs <;> ring
  have sq : (∑ y, ∑ z, if y ≠ z then e y z else 0) = (∑ y, ∑ z, if E y z then e y z else 0) + ∑ y, ∑ z, if y ≠ z ∧ ¬E y z then e y z else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases ed : E y z
    · rw [if_pos (hE y z ed), if_pos ed, if_neg fun h => h.2 ed, add_zero]
    · by_cases n : y ≠ z
      · rw [if_pos n, if_neg ed, if_pos ⟨n, ed⟩, zero_add]
      · rw [if_neg n, if_neg ed, if_neg fun h => n h.1, zero_add]
  rw [sp, sq]; linarith
end Count

/-! ### Faces as sets -/
variable {Y : Config} (A : Faceted Y)

/-- The value of a face, from a function of a corner and the two others. -/
def fv (G : Label → Label → Label → ℝ) (t : Finset Label) : ℝ :=
  1 / 2 * ∑ x, ∑ y, ∑ z, if (x ∈ t ∧ y ∈ t ∧ z ∈ t) ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x then G x y z else 0

theorem fv_three (G : Label → Label → Label → ℝ) (hG : ∀ x y z, G x y z = G x z y) {x y z : Label} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    fv G {x, y, z} = G x y z + G y x z + G z x y := by
  have r : ∀ f : Label → ℝ, (∑ w, if w ∈ ({x, y, z} : Finset Label) then f w else 0) = f x + f y + f z := fun f => by
    rw [sum_ite_mem, univ_inter, sum_insert (by simp [xy, xz]), sum_pair yz, add_assoc]
  have s : ∀ a b c : Label, (if (a ∈ ({x, y, z} : Finset Label) ∧ b ∈ ({x, y, z} : Finset Label) ∧ c ∈ ({x, y, z} : Finset Label)) ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a then G a b c else 0) =
      if a ∈ ({x, y, z} : Finset Label) then (if b ∈ ({x, y, z} : Finset Label) then (if c ∈ ({x, y, z} : Finset Label) then
        (if a ≠ b ∧ b ≠ c ∧ c ≠ a then G a b c else 0) else 0) else 0) else 0 := fun a b c => by
    by_cases h1 : a ∈ ({x, y, z} : Finset Label) <;> by_cases h2 : b ∈ ({x, y, z} : Finset Label) <;> by_cases h3 : c ∈ ({x, y, z} : Finset Label) <;>
      simp only [h1, h2, h3, true_and, false_and, and_false, if_true, if_false]
  unfold fv
  simp only [s]
  have pull : ∀ (P : Prop) [Decidable P] (f : Label → ℝ), (∑ w, if P then f w else 0) = if P then ∑ w, f w else 0 := fun P _ f => by
    split_ifs <;> simp
  simp only [pull, r]
  simp only [ne_eq, not_true_eq_false, false_and, and_false, if_false, xy, xy.symm, yz, yz.symm, xz, xz.symm, not_false_eq_true, and_true, if_true, add_zero, zero_add]
  rw [hG x z y, hG y z x, hG z y x]; ring

/-- The sum over all faces is a sum over ordered triples. -/
theorem sum_fv (fac : faces A.mask ⊆ A.tiles) (G : Label → Label → Label → ℝ) :
    ∑ t ∈ A.tiles, fv G t = 1 / 2 * ∑ x, ∑ y, ∑ z, if triangle A.mask x y z then G x y z else 0 := by
  unfold fv
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have key : ∀ t ∈ A.tiles, (x ∈ t ∧ y ∈ t ∧ z ∈ t) → x ≠ y ∧ y ≠ z ∧ z ≠ x → t = {x, y, z} := fun t ht m d => by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exacts [m.1, m.2.1, m.2.2]
    · rw [A.tile_card ht, card_eq_three.mpr ⟨x, y, z, d.1, d.2.2.symm, d.2.1, rfl⟩]
  by_cases tr : triangle A.mask x y z
  · rw [if_pos tr]
    have mem := fac (triangle_in_faces A.mask_sym tr)
    have d : x ≠ y ∧ y ≠ z ∧ z ≠ x := ⟨tr.1, tr.2.1, tr.2.2.1⟩
    rw [sum_eq_single_of_mem _ mem fun t ht ne => if_neg fun h => ne (key t ht h.1 h.2)]
    rw [if_pos ⟨by simp, d⟩]
  · rw [if_neg tr]
    refine sum_eq_zero fun t ht => if_neg fun h => tr ?_
    have := key t ht h.1 h.2
    exact A.tile_triangle h.2.1 h.2.2.2.symm h.2.2.1 (this ▸ ht)

/-- The angles at a vertex, over ordered pairs. -/
theorem angle_pairs (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h) (fac : faces A.mask ⊆ A.tiles) (x : Label) :
    (∑ y, ∑ z, if triangle A.mask x y z then angle (product Y y z) (product Y x y) (product Y x z) else 0) = 4 * Real.pi := by
  have s := A.angle_sum hy hh cap fac x
  have ts : ∀ y z, triangle A.mask x y z → triangle A.mask x z y := fun y z t =>
    ⟨t.2.2.1.symm, t.2.1.symm, t.1.symm, (A.mask_sym ..).trans t.2.2.2.2.2, (A.mask_sym ..).trans t.2.2.2.2.1, (A.mask_sym ..).trans t.2.2.2.1⟩
  have as : ∀ y z, angle (product Y y z) (product Y x y) (product Y x z) = angle (product Y z y) (product Y x z) (product Y x y) := fun y z => by
    unfold angle
    rw [show product Y y z = product Y z y from real_inner_comm .., mul_comm (product Y x y), mul_comm (1 - product Y x y ^ 2)]
  have s' : (∑ y, ∑ z, if z < y ∧ triangle A.mask x y z then angle (product Y y z) (product Y x y) (product Y x z) else 0) = 2 * Real.pi := by
    rw [sum_comm, ← s]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    rw [as y z]
    exact if_congr ⟨fun h => ⟨h.1, ts _ _ h.2⟩, fun h => ⟨h.1, ts _ _ h.2⟩⟩ rfl rfl
  have : (∑ y, ∑ z, if triangle A.mask x y z then angle (product Y y z) (product Y x y) (product Y x z) else 0) =
      (∑ y, ∑ z, if y < z ∧ triangle A.mask x y z then angle (product Y y z) (product Y x y) (product Y x z) else 0) +
      ∑ y, ∑ z, if z < y ∧ triangle A.mask x y z then angle (product Y y z) (product Y x y) (product Y x z) else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases t : triangle A.mask x y z
    · rcases lt_or_gt_of_ne t.2.1 with l | l
      · rw [if_pos t, if_pos ⟨l, t⟩, if_neg fun h => (lt_asymm l h.1), add_zero]
      · rw [if_pos t, if_neg fun h => (lt_asymm l h.1), if_pos ⟨l, t⟩, zero_add]
    · rw [if_neg t, if_neg fun h => t h.2, if_neg fun h => t h.2, add_zero]
  rw [this, s, s']; ring
end T21.Face
#print axioms T21.Face.count
#print axioms T21.Face.fv_three
#print axioms T21.Face.sum_fv
#print axioms T21.Face.angle_pairs
