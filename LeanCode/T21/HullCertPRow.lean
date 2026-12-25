import T21.HullCertPCut
import T21.HullCertPState

/-! # The long edges of a minimizer whose hull is a row: from certificates and a tree to `RowList` -/
noncomputable section
namespace T21.HC1
open Finset T21.Hull27 T21.Hull27.Atlas CaseGeometry T21.Gen
open T21.Cls hiding byt lab1 byt_lt force_eq
open T21.Face.K (Fa Pr)
open T21.Face (VecP edgeOK mX bX vec_of)
open scoped Classical

/-! ### Data of a row -/
/-- the vertex with the label `v = 1 .. 21` -/
def lb (v : ℕ) : Label := ⟨(v + 20) % 21, Nat.mod_lt _ (by norm_num)⟩
theorem lb_inj {x y : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 21) (h3 : 1 ≤ y) (h4 : y ≤ 21) (h : lb x = lb y) : x = y := by
  have : (x + 20) % 21 = (y + 20) % 21 := congrArg Fin.val h
  omega
/-- the two vertices of the edge `e` -/
abbrev ea (F E e : ℕ) : Label := lb (fv F (nx (s1 E e)))
abbrev eb (F E e : ℕ) : Label := lb (fv F (nx (nx (s1 E e))))

/-- `F` is a code of the row `r`, `E`, `W` list its edges, `FE` the edges of its faces, and `es` the edges as pairs of vertices -/
structure RowD (r F E W FE : ℕ) (es : List (Label × Label)) : Prop where
  edg : EdgOK F E W
  adj : ∀ y < 114, adjacent r (lb (fv F y)) (lb (fv F (nx y))) = true
  conn : ∀ i < 38, i = 0 ∨ ∃ y < 3 * i, ∃ t < 3, fv F y = fv F (nx (3 * i + t)) ∧ fv F (nx y) = fv F (3 * i + t) ∧ fv F (nx (nx y)) ≠ fv F (nx (nx (3 * i + t)))
  fe : ∀ i < 38, ∀ t < 3, bt FE (24 * i + 8 * t) 8 < 57 ∧ (s1 E (bt FE (24 * i + 8 * t) 8) = 3 * i + t ∨ s2 E (bt FE (24 * i + 8 * t) 8) = 3 * i + t)
  len : es.length = 57
  es : ∀ e < 57, es[e]? = some (ea F E e, eb F E e) ∨ es[e]? = some (eb F E e, ea F E e)

/-- the edge table `g` belongs to the automorphism `τ` of the row -/
structure AutD (r F E g : ℕ) (τ : List Label) : Prop where
  adj : ∀ i j : Label, adjacent r (τ.getD i.val 0) (τ.getD j.val 0) = adjacent r i j
  inj : ∀ i j : Label, τ.getD i.val 0 = τ.getD j.val 0 → i = j
  map : ∀ e < 57, img g e < 57 ∧ ((τ.getD (ea F E e).val 0 = ea F E (img g e) ∧ τ.getD (eb F E e).val 0 = eb F E (img g e)) ∨
    (τ.getD (ea F E e).val 0 = eb F E (img g e) ∧ τ.getD (eb F E e).val 0 = ea F E (img g e)))

section row
variable {r F E W FE : ℕ} {es : List (Label × Label)} {Y : Config} {A : Faceted Y}

/-- **The code of a row fits**, with the orientation of the hull or the other one, for every relabelling. -/
theorem lay_row (h07 : Known) (hY : minimizes Y) (d : RowD r F E W FE es) {σ : Equiv.Perm Label} (a : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) :
    ∃ T, (T = A.atlas ∨ T = flip A.atlas) ∧ Lay T F fun v => σ (lb v) := by
  obtain ⟨R, pure, -⟩ := tri_facts h07 hY A (T := A.atlas) (.inl rfl)
  have D := darts_of d.edg.darts
  set φ : ℕ → Label := fun v => σ (lb v) with hφ
  have inj : ∀ x y, 1 ≤ x → x ≤ 21 → 1 ≤ y → y ≤ 21 → φ x = φ y → x = y := fun x y h1 h2 h3 h4 h => lb_inj h1 h2 h3 h4 (σ.injective h)
  have ed : ∀ y < 114, A.atlas.edge (φ (fv F y)) (φ (fv F (nx y))) := fun y hy => by
    show adjacent A.mask (σ _) (σ _) = true
    rw [a]; exact d.adj y hy
  let S : ℕ → Prop := fun y => A.atlas.Tri (φ (fv F y)) (φ (fv F (nx y))) (φ (fv F (nx (nx y))))
  have alt : ∀ y < 114, S y ∨ A.atlas.Tri (φ (fv F (nx (nx y)))) (φ (fv F (nx y))) (φ (fv F y)) := fun y hy =>
    R.clique _ _ _ (ed y hy) (ed _ (nx_lt hy)) (by have := ed _ (nx_lt (nx_lt hy)); rwa [nx3] at this)
  have rot : ∀ y, S y → S (nx y) := fun y h => by have := h.rot; show A.atlas.Tri _ _ _; rwa [nx3]
  have rot' : ∀ y, S (nx y) ↔ S y := fun y => ⟨fun h => by have := rot _ (rot _ h); rwa [nx3] at this, rot y⟩
  -- neighbours have the same orientation
  have step : ∀ y < 114, ∀ z < 114, fv F y = fv F (nx z) → fv F (nx y) = fv F z → fv F (nx (nx y)) ≠ fv F (nx (nx z)) → (S y ↔ S z) := by
    intro y hy z hz e1 e2 ne
    have b1 := D.1 _ (nx_lt (nx_lt hy)); have b2 := D.1 _ (nx_lt (nx_lt hz))
    have ne' : φ (fv F (nx (nx y))) ≠ φ (fv F (nx (nx z))) := fun h => ne (inj _ _ b1.1 b1.2.1 b2.1 b2.2.1 h)
    constructor
    · intro h
      rcases alt z hz with k | k
      · exact k
      · have u := h.a.next; have v := k.rot.a.next
        rw [← e1, ← e2] at v
        exact absurd (u.symm.trans v) ne'
    · intro h
      rcases alt y hy with k | k
      · exact k
      · have u := h.a.next; have v := k.rot.a.next
        rw [e1, e2] at v
        exact absurd (v.symm.trans u) ne'
  have base : ∀ i < 38, ∀ t < 3, (S (3 * i + t) ↔ S (3 * i)) := by
    intro i _ t ht
    have h1 := rot' (3 * i); have h2 := rot' (3 * i + 1)
    rw [nx_0] at h1; rw [nx_1] at h2
    interval_cases t
    · exact Iff.rfl
    · exact h1
    · exact h2.trans h1
  have all : ∀ i, i < 38 → (S (3 * i) ↔ S 0) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases d.conn i hi with rfl | ⟨y, hy, t, ht, e1, e2, ne⟩
      · exact Iff.rfl
      · have k := step y (by omega) (3 * i + t) (by omega) e1 e2 ne
        have q := base (y / 3) (by omega) (y % 3) (Nat.mod_lt _ (by norm_num))
        rw [Nat.div_add_mod] at q
        exact (base i hi t ht).symm.trans (k.symm.trans (q.trans (ih (y / 3) (by omega) (by omega))))
  have full : ∀ y < 114, (S y ↔ S 0) := by
    intro y hy
    have q := base (y / 3) (by omega) (y % 3) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod] at q
    exact q.trans (all (y / 3) (by omega))
  by_cases s : S 0
  · exact ⟨A.atlas, .inl rfl, inj, fun y hy => (full y hy).mpr s⟩
  · refine ⟨flip A.atlas, .inr rfl, inj, fun y hy => ?_⟩
    rcases alt y hy with k | k
    · exact absurd ((full y hy).mp k) s
    · exact (tri_flip R k).rot.rot

/-- The sets of long edges, for all relabellings that turn the hull into the row -/
def RV (A : Faceted Y) (r F E : ℕ) (x : ℕ → Bool) : Prop :=
  ∃ σ : Equiv.Perm Label, (∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) ∧ ∀ e, x e = lg Y F (fun v => σ (lb v)) (s1 E e)

/-- `D` is a certificate for the hull `F` with some function set -/
def RowCut (F E W D : ℕ) : Prop := ∃ (p : Pr) (m : ℕ) (H : List ℕ) (b dd X V th : ℕ), SetOK F E W p m H b dd X V th ∧ rcut V th E D = true

theorem td_ok (h07 : Known) (hY : minimizes Y) {T : TD} (d : RowD r F T.E W T.FE es) (hs : T.s = 0) (hz : T.z = 20) (hu : T.u = 3496)
    (cuts : ∀ i < T.nD, RowCut F T.E W (T.D i)) (auts : ∀ i < T.nG, ∃ τ, AutD r F T.E (T.g i) τ) : TDOK T (RV A r F T.E) where
  cut := by
    rintro i hi x ⟨σ, a, hx⟩
    obtain ⟨p, m, H, b, dd, X, V, th, ok, c⟩ := cuts i hi
    obtain ⟨T', hT, L⟩ := lay_row h07 hY d a
    have := cut_row h07 ok c hY A hT L
    rw [hu]
    have e : T.d i = dsum (T.D i) T.E := by funext e; unfold TD.d; rw [hs, hz]
    rw [e, show x = _ from funext hx]; exact this
  aut := by
    intro i hi
    obtain ⟨τ, q⟩ := auts i hi
    refine ⟨fun e he => (q.map e he).1, ?_⟩
    rintro x ⟨σ, a, hx⟩
    let t : Equiv.Perm Label := Equiv.ofBijective (fun i => τ.getD i.val 0) (Finite.injective_iff_bijective.mp fun i j h => q.inj i j h)
    refine ⟨fun e => lg Y F (fun v => (t.trans σ) (lb v)) (s1 T.E e), ⟨t.trans σ, fun i j => (a _ _).trans (q.adj i j), fun _ => rfl⟩, fun e he => ?_⟩
    rw [hx]
    unfold lg
    show long Y (σ (τ.getD (ea F T.E e).val 0)) (σ (τ.getD (eb F T.E e).val 0)) = _
    rcases (q.map e he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, long_symm]
  face := by
    rintro i hi x ⟨σ, a, hx⟩ ⟨h0, h1, h2⟩
    obtain ⟨T', hT, L⟩ := lay_row h07 hY d a
    have f0 : Nat.land (T.f i) 255 = bt T.FE (24 * i + 8 * 0) 8 := by unfold TD.f; rw [land_eq _ 8 (by norm_num), bt_bt _ _ _ _ _ (by norm_num)]
    have f1 : Nat.land (Nat.shiftRight (T.f i) 8) 255 = bt T.FE (24 * i + 8 * 1) 8 := by unfold TD.f; rw [fld_eq _ _ 8 (by norm_num), bt_bt _ _ _ _ _ (by norm_num)]
    have f2 : Nat.shiftRight (T.f i) 16 = bt T.FE (24 * i + 8 * 2) 8 := by
      unfold TD.f
      have l := bt_lt T.FE (24 * i) 16
      show bt T.FE (24 * i) 24 >>> 16 = _
      rw [Nat.shiftRight_eq_div_pow, show 24 = 16 + 8 by norm_num, bt_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add]
    rw [f0] at h0; rw [f1] at h1; rw [f2] at h2
    -- a side of the face is long if its edge is long
    have k : ∀ t < 3, x (bt T.FE (24 * i + 8 * t) 8) = true → lg Y F (fun v => σ (lb v)) (3 * i + t) = true := by
      intro t ht h
      obtain ⟨he, q⟩ := d.fe i hi t ht
      generalize bt T.FE (24 * i + 8 * t) 8 = e at *
      rw [hx] at h
      rcases q with q | q
      · rw [← q]; exact h
      · obtain ⟨r1, r2⟩ := d.edg.rev e he
        rw [← q, ← h]; unfold lg; rw [r1, r2, long_symm]
    have s := lay_short h07 hY A hT L (x := 3 * i) (by omega)
    rw [nx_0, nx_1] at s
    exact s ⟨k 0 (by norm_num) h0, k 1 (by norm_num) h1, k 2 (by norm_num) h2⟩

/-- **The list of a row** from one tree: the long edges of a minimizer with the hull `r` belong to an entry of the list, up to a relabelling. -/
theorem row_list (h07 : Known) {T : TD} (d : RowD r F T.E W T.FE es) (hs : T.s = 0) (hz : T.z = 20) (hu : T.u = 3496)
    (cuts : ∀ i < T.nD, RowCut F T.E W (T.D i)) (auts : ∀ i < T.nG, ∃ τ, AutD r F T.E (T.g i) τ) {tr : Tree} (h : tree T tr [] 0 [] 0 = true) :
    RowList r es T.K := by
  rintro Y hY A ⟨σ, a⟩
  have ok : TDOK T (RV A r F T.E) := td_ok h07 hY d hs hz hu cuts auts
  obtain ⟨x, ⟨ρ, a', hx⟩, p, hp, l1, l2⟩ := tree_sound ok tr h ⟨σ, a, fun _ => rfl⟩ (Side1.nil ..) (Side1.nil ..)
  refine ⟨ρ, a', p, hp, fun e i j he => ?_⟩
  have e75 : e < 57 := by
    have := (List.getElem?_eq_some_iff.mp he).1
    rwa [d.len] at this
  have key : long Y (ρ i) (ρ j) = x e := by
    rw [hx]
    unfold lg
    rcases d.es e e75 with k | k
    · rw [he] at k; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k); rfl
    · rw [he] at k; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k); exact long_symm ..
  exact ⟨fun b => long_true (key.trans (l1 e b)), fun b => long_false (key.trans (l2 e b))⟩
end row

/-! ### Function sets from kernel checks -/
def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n
theorem sumN_eq (f : ℕ → ℕ) : ∀ n, sumN f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← sumN_eq f n]; rfl
theorem thr_ok {H : List ℕ} {m d th : ℕ} (h : 64 * 1048576 * 791283245 + 64 * (159383400 * 1000000 + 6283186 * (21 * m + sumN (fun v => bt d (32 * (v + 1)) 32) 21)) +
    21000000 * Face.K.sum H ≤ 64 * th + 441000000 * H.getD 0 0) : ThR H m d th := by
  rw [sumN_eq] at h
  have h' : (64 * 1048576 * 791283245 + 64 * (159383400 * 1000000 + 6283186 * (21 * m + ∑ v ∈ range 21, ((bt d (32 * (v + 1)) 32 : ℕ) : ℝ))) + 21000000 * (Face.K.sum H : ℕ) : ℝ) ≤
    64 * th + 441000000 * (H.getD 0 0 : ℕ) := by exact_mod_cast h
  unfold ThR Face.e0 T21.U
  rw [sum_add_distrib, sum_const, card_range]
  have h0 : (0 : ℝ) ≤ ∑ v ∈ range 21, ((bt d (32 * (v + 1)) 32 : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have p := Real.pi_lt_d6
  generalize ∑ v ∈ range 21, ((bt d (32 * (v + 1)) 32 : ℕ) : ℝ) = Q at *
  generalize ((Face.K.sum H : ℕ) : ℝ) = s at *
  generalize ((H.getD 0 0 : ℕ) : ℝ) = t at *
  norm_num at h' ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr p.le) hm, mul_nonneg (sub_nonneg.mpr p.le) h0]

theorem set_of {F E W : ℕ} {p : Pr} {m : ℕ} {H : List ℕ} {b dd X V th : ℕ} (core : Core p m H b) (edg : EdgOK F E W)
    (hv : allN (fun x => Face.K.xOK mX bX (rx1 ⟨F, dd, X, V, W, b⟩ x)) 114 0 = true)
    (he : allN (fun e => edgeOK b (rx1 ⟨F, dd, X, V, W, b⟩ (s1 E e)) (rx1 ⟨F, dd, X, V, W, b⟩ (s2 E e))) 57 0 = true)
    (hs : allN (fun j => Nat.blt (bt V (32 * j) 32) 67108864) 266 0 = true) (good : ∀ i, 0 ≤ i → i < 38 → RS.Ok ⟨F, dd, X, V, W, b⟩ p m i)
    (hth : ThR H m dd th) : SetOK F E W p m H b dd X V th where
  core := core
  edg := edg
  vec := fun x hx => vec_of (allN_ex hv x (Nat.zero_le _) (by omega))
  pair := fun e h => allN_ex he e (Nat.zero_le _) (by omega)
  small := fun j hj => by have := Nat.le_of_ble_eq_true (allN_ex hs j (Nat.zero_le _) (by omega)); norm_num; omega
  good := fun i hi => good i (Nat.zero_le _) hi
  thr := hth
end T21.HC1
#print axioms T21.HC1.row_list
#print axioms T21.HC1.set_of
