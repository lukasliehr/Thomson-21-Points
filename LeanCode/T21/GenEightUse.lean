import T21.GenBlk
import T21.GenZero
import T21.EightClose

/-! # Classes with one vertex of degree 8: from the search to `C8.Shut8` -/
noncomputable section
namespace T21.Gen
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry

/-- The hull of a minimizer with one vertex of degree 8, all others of degree at most 7, `a` of degree 4 and `b` of degree 7, is one of the first `nH`
hulls of the list, or its mirror image. -/
def Among8 (HH nH a b : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) →
  C8.nd A 8 = 1 → C8.nd A 4 = a → C8.nd A 7 = b → ∃ k < nH, Fit A.atlas (hullAt HH k) ∨ Fit (flip A.atlas) (hullAt HH k)

/-- The prices `C` for the stars with 4 to 8 neighbours are valid for all minimizers with these numbers of degrees: every vertex has a slack that is at least
the entry of its star (degree 8 has the letter 7), and the sum of the slacks is at most the budget. -/
def Price8 (C : Gen.Cls) (a b : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) →
  C8.nd A 8 = 1 → C8.nd A 4 = a → C8.nd A 7 = b → ∃ s : Label → ℕ, Both A.atlas s (fun h ds => C.sl h (ds.map (min · 7))) ∧ ∑ v, s v ≤ C.B

theorem price8_zero (a b : ℕ) : Price8 Z8 a b := fun _ _ _ _ _ _ _ =>
  ⟨fun _ => 0, ⟨fun _ _ _ => (val_Z8 _ _ _).le, fun _ _ _ => (val_Z8 _ _ _).le⟩, by simp⟩

theorem input8 (h07 : Known) {C : Gen.Cls} {a b n5 n6 : ℕ} (P : Price8 C a b) {Y : Config} (hY : minimizes Y) (A : Faceted Y)
    (h8 : ∀ v, (A.atlas.nbr v).card ≤ 8) (e8 : C8.nd A 8 = 1) (ea : C8.nd A 4 = a) (eb : C8.nd A 7 = b)
    (e5 : n5 + 2 * a = 14 + b) (e6 : n6 + 2 * b = 6 + a) : ∃ s, Input8 A.atlas s C [a, n5, n6, b] := by
  obtain ⟨s, B, le⟩ := P Y hY A h8 e8 ea eb
  obtain ⟨deg, cnt⟩ := C8.degrees h07 hY A
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have pure := A.pure_atlas hY.1 hh cap fac
  have sph := (A.sphere_counts hY.1 hh cap fac deg).1
  have e1 := C8.sum_deg A deg h8 (fun _ => 1)
  have e2 := C8.sum_deg A deg h8 (fun h => h)
  rw [C8.Icc48] at e1 e2
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  beta_reduce at e1 e2
  refine ⟨s, sph, pure, ?_, ?_, fun k h4 h7 => ?_, B, le⟩
  · rw [show relation A.atlas = adjacent A.mask from funext fun i => funext (A.atlas_edges i)]
    exact A.connected_graph hY.1 (by norm_num) (h07.s19 Y hY)
  · obtain ⟨v, hv⟩ := card_eq_one.mp e8
    have m : v ∈ univ.filter fun v => (A.atlas.nbr v).card = 8 := by rw [hv]; exact mem_singleton_self v
    refine ⟨v, (mem_filter.mp m).2, fun z zv => ?_⟩
    by_contra k
    have : z ∈ univ.filter fun v => (A.atlas.nbr v).card = 8 := mem_filter.mpr ⟨mem_univ _, by have := h8 z; omega⟩
    rw [hv] at this; exact zv (mem_singleton.mp this)
  · show C8.nd A k = _
    have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.sub_self, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] <;> omega

/-- **A searched class with a root of degree 8** -/
theorem search8 (h07 : Known) {C : Gen.Cls} {a b n5 n6 HH nH : ℕ} {R : List (List ℕ)} (tab : TabOk C.t) (P : Price8 C a b)
    (cl : Shuts8 (orJ (sumJ []) (orJ (nineJ noH) (hullJ HH nH))) (up [a, n5, n6, b]) C R)
    (cm : cover C.t C.B [a, n5, n6, b] R 8 = true) (good : goodHulls HH nH 0 = true)
    (e5 : n5 + 2 * a = 14 + b) (e6 : n6 + 2 * b = 6 + a) : Among8 HH nH a b := fun Y hY A h8 e8 ea eb => by
  obtain ⟨s, I⟩ := input8 h07 P hY A h8 e8 ea eb e5 e6
  exact list8 tab cl cm good I fun F D h => absurd h (by simp [noH])

/-- **The class is excluded if all hulls of its list are excluded.** -/
theorem Among8.shut {HH nH a b : ℕ} (h : Among8 HH nH a b) (each : ∀ k < nH, NoHull (hullAt HH k)) :
    C8.Shut8 fun x y z => z = 1 ∧ (x, y) = (a, b) := fun Y hY A h8 ⟨e8, e⟩ => by
  obtain ⟨ea, eb⟩ := Prod.mk.inj e
  obtain ⟨k, hk, fit⟩ := h Y hY A h8 e8 ea eb
  exact each k hk Y hY A h8 fit

end T21.Gen
#print axioms T21.Gen.search8
#print axioms T21.Gen.Among8.shut
