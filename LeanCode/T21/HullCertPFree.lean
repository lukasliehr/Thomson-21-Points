import T21.HullCertPRow
import T21.GenNineTab

/-! # Hulls that need a case distinction: a tree with an empty list excludes the hull

Also the lemma that joins the lists of hulls. -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry T21.Gen
open T21.Cls hiding byt lab1 byt_lt force_eq
open scoped Classical

section free
variable {F E W FE : ℕ} {Y : Config} {A : Faceted Y}

/-- The sets of long edges for all ways to fit the code -/
def FV (A : Faceted Y) (F E : ℕ) (x : ℕ → Bool) : Prop :=
  ∃ (T : Atlas) (φ : ℕ → Label), (T = A.atlas ∨ T = flip A.atlas) ∧ Lay T F φ ∧ ∀ e, x e = lg Y F φ (s1 E e)

/-- `FE` lists the edges of the faces -/
def FaceD (E FE : ℕ) : Prop := ∀ i < 38, ∀ t < 3, bt FE (24 * i + 8 * t) 8 < 57 ∧
  (s1 E (bt FE (24 * i + 8 * t) 8) = 3 * i + t ∨ s2 E (bt FE (24 * i + 8 * t) 8) = 3 * i + t)

theorem td_free (h07 : Known) (hY : minimizes Y) {T : TD} (edg : EdgOK F T.E W) (fe : FaceD T.E T.FE) (hs : T.s = 0) (hz : T.z = 20) (hu : T.u = 3496)
    (cuts : ∀ i < T.nD, RowCut F T.E W (T.D i)) (hG : T.nG = 0) : TDOK T (FV A F T.E) where
  cut := by
    rintro i hi x ⟨T', φ, hT, L, hx⟩
    obtain ⟨p, m, H, b, dd, X, V, th, ok, c⟩ := cuts i hi
    have := cut_row h07 ok c hY A hT L
    rw [hu]
    have e : T.d i = dsum (T.D i) T.E := by funext e; unfold TD.d; rw [hs, hz]
    rw [e, show x = _ from funext hx]; exact this
  aut := by intro i hi; omega
  face := by
    rintro i hi x ⟨T', φ, hT, L, hx⟩ ⟨h0, h1, h2⟩
    have f0 : Nat.land (T.f i) 255 = bt T.FE (24 * i + 8 * 0) 8 := by unfold TD.f; rw [land_eq _ 8 (by norm_num), bt_bt _ _ _ _ _ (by norm_num)]
    have f1 : Nat.land (Nat.shiftRight (T.f i) 8) 255 = bt T.FE (24 * i + 8 * 1) 8 := by unfold TD.f; rw [fld_eq _ _ 8 (by norm_num), bt_bt _ _ _ _ _ (by norm_num)]
    have f2 : Nat.shiftRight (T.f i) 16 = bt T.FE (24 * i + 8 * 2) 8 := by
      unfold TD.f
      have l := bt_lt T.FE (24 * i) 16
      show bt T.FE (24 * i) 24 >>> 16 = _
      rw [Nat.shiftRight_eq_div_pow, show 24 = 16 + 8 by norm_num, bt_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add]
    rw [f0] at h0; rw [f1] at h1; rw [f2] at h2
    have k : ∀ t < 3, x (bt T.FE (24 * i + 8 * t) 8) = true → lg Y F φ (3 * i + t) = true := by
      intro t ht h
      obtain ⟨he, q⟩ := fe i hi t ht
      generalize bt T.FE (24 * i + 8 * t) 8 = e at *
      rw [hx] at h
      rcases q with q | q
      · rw [← q]; exact h
      · obtain ⟨r1, r2⟩ := edg.rev e he
        rw [← q, ← h]; unfold lg; rw [r1, r2, long_symm]
    have s := lay_short h07 hY A hT L (x := 3 * i) (by omega)
    rw [nx_0, nx_1] at s
    exact s ⟨k 0 (by norm_num) h0, k 1 (by norm_num) h1, k 2 (by norm_num) h2⟩

/-- **A tree without open cases excludes the hull `F`.** -/
theorem hull_tree (h07 : Known) {T : TD} (edg : EdgOK F T.E W) (fe : FaceD T.E T.FE) (hs : T.s = 0) (hz : T.z = 20) (hu : T.u = 3496)
    (cuts : ∀ i < T.nD, RowCut F T.E W (T.D i)) (hG : T.nG = 0) (hK : T.K = []) {tr : Tree} (h : tree T tr [] 0 [] 0 = true) : NoHull F := by
  intro Y hY A _ fit
  obtain ⟨T', hT, φ, inj, tri⟩ : ∃ T', (T' = A.atlas ∨ T' = flip A.atlas) ∧ Fit T' F := by
    rcases fit with f | f
    · exact ⟨_, .inl rfl, f⟩
    · exact ⟨_, .inr rfl, f⟩
  obtain ⟨x, -, p, hp, -⟩ := tree_sound (td_free (A := A) h07 hY edg fe hs hz hu cuts hG) tr h ⟨T', φ, hT, lay_of inj tri, fun _ => rfl⟩ (Side1.nil ..) (Side1.nil ..)
  rw [hK] at hp
  exact absurd hp (List.not_mem_nil)
end free

/-! ### The list of the hulls -/
theorem nh_app {HL : ℕ} {l l' : List ℕ} (h : ∀ k ∈ l, NoHull (hullAt HL k)) (h' : ∀ k ∈ l', NoHull (hullAt HL k)) : ∀ k ∈ l ++ l', NoHull (hullAt HL k) :=
  fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)
/-- the numbers of the list and the bits of `a` together are all numbers below `n` -/
def coversA (n : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => Nat.beq a (Nat.sub (Nat.pow 2 n) 1)) (fun j _ ih a => T21.Cls.force (Nat.lor a (Nat.shiftLeft 1 j)) ih) l
/-- all numbers below `n` occur in the list -/
def covers (n : ℕ) (l : List ℕ) : Bool := coversA n l 0
theorem coversA_ok {n : ℕ} : ∀ {l : List ℕ} {a : ℕ}, coversA n l a = true → ∀ k < n, a.testBit k = true ∨ k ∈ l
  | [], a, h, k, hk => by
    have e : a = 2 ^ n - 1 := Nat.eq_of_beq_eq_true h
    left; rw [e, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  | j :: l, a, h, k, hk => by
    have h : T21.Cls.force (Nat.lor a (Nat.shiftLeft 1 j)) (coversA n l) = true := h
    rw [Cls.force_eq] at h
    rcases coversA_ok h k hk with b | b
    · have b : (a ||| 1 <<< j).testBit k = true := b
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow] at b
      rcases b with b | b
      · exact .inl b
      · exact .inr (of_decide_eq_true b ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ b)
theorem priced_of {HL nL : ℕ} {l : List ℕ} (c : covers nL l = true) (h : ∀ k ∈ l, NoHull (hullAt HL k)) : Priced HL nL := by
  intro k hk
  rcases coversA_ok c k hk with b | b
  · exact absurd b (by simp)
  · exact h k b
end T21.HC1
#print axioms T21.HC1.hull_tree
#print axioms T21.HC1.priced_of
