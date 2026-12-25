import T21.GenNineUse

/-! # Searched classes without prices

The table of the class is zero and the budget is 0, so the search lists every triangulation with the given degrees.
Nothing has to be known about the energy of a star. `C00` is the same as `free` of `T21/GenJoin.lean`. -/

noncomputable section
namespace T21.Gen
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry T21.Cls

/-- the class data without prices -/
def C00 : Gen.Cls := ⟨0, .row 0⟩

theorem sl_C00 (h : ℕ) (ds : List ℕ) : C00.sl h ds = 0 := by
  show (0 : ℕ) / _ % _ = 0
  rw [Nat.zero_div, Nat.zero_mod]

theorem tabOk_C00 : TabOk C00.t := free_tab

/-- **Input of a search without prices** -/
theorem zero_input (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (h7 : ∀ v, (A.atlas.nbr v).card ≤ 7) {a n5 n6 b : ℕ}
    (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 9 + a)
    (ha : Cls.cn A.atlas 0 = a) (hb : Cls.cn A.atlas 3 = b) : Input A.atlas (fun _ => 0) C00 [a, n5, n6, b] :=
  free_input h07 hY A h7 ha hb e5 e6

/-- **A searched class without prices** -/
theorem search_zero (h07 : Known) {H : ℕ → ℕ → Bool} {HH nH n5 n6 a b : ℕ}
    (h : Search (orJ (sumJ []) (orJ (nineJ H) (hullJ HH nH))) C00 [a, n5, n6, b]) (good : goodHulls HH nH 0 = true)
    (e5 : n5 + 2 * a = 12 + b) (e6 : n6 + 2 * b = 9 + a) (no : None9 H) :
    Among HH nH a b := fun Y hY A h7 ha hb =>
  flip2 _ _ (zero_input h07 hY A h7 e5 e6 ha hb) h good (fun E hE => absurd hE List.not_mem_nil) (no Y hY A (fun v => (h7 v).trans (by norm_num)))

/-- the test that excludes nothing -/
theorem none9_noH : None9 noH := fun _ _ _ _ _ _ h => absurd h (by simp [noH])

end T21.Gen
#print axioms T21.Gen.search_zero
