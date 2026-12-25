import T21.GenRoot
import T21.GenUnit
import T21.GenNine

/-! # The search with one vertex of degree 8 as root

`N = [n4, n5, n6, n7]` are the numbers of the vertices of degree 4, 5, 6, 7; one more vertex has degree 8. The program and the units are the
ones of the ordinary search; the vertex of degree 8 is counted as a vertex of degree 7 whose star is complete (`T21/GenStar.lean`), so the first states
have the numbers `up N`. A table `C` of prices has entries for stars with 4 to 8 neighbours; a neighbour of degree 8 has the letter 7. The price of the
root is in the bank from the beginning. -/
noncomputable section
namespace T21.Gen
open Finset T21.Hull27 T21.Hull27.Atlas

/-- one vertex of degree 7 more -/
def up (N : List ℕ) : List ℕ := [N.getD 0 0, N.getD 1 0, N.getD 2 0, N.getD 3 0 + 1]

/-- What the search needs from the triangulation -/
structure Input8 (T : Atlas) (s : Label → ℕ) (C : Cls) (N : List ℕ) : Prop where
  sphere : T.Sphere
  pure : T.Pure
  conn : Linked (relation T) (support (relation T))
  one : ∃ v, (T.nbr v).card = 8 ∧ ∀ z, z ≠ v → (T.nbr z).card ≤ 7
  num : ∀ k, 4 ≤ k → k ≤ 7 → (univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0
  price : Both T s fun h ds => C.sl h (ds.map (min · 7))
  sum : ∑ v, s v ≤ C.B

/-- the class data without prices -/
def Z8 : Cls := ⟨0, .row 0⟩
theorem val_Z8 (st h i : ℕ) : tabVal Z8.t st h i = 0 := by show 0 / _ % _ = 0; rw [Nat.zero_div]

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {N : List ℕ} {J : List ℕ → ℕ → Bool}

theorem Input8.ctx (I : Input8 T s C N) : Ctx T s C :=
  ⟨I.sphere, I.pure, I.conn, fun v => ⟨le_min (I.sphere.degree v) (by norm_num), min_le_right _ _⟩, I.sum⟩
theorem Input8.flip (I : Input8 T s C N) : Input8 (flip T) s C N :=
  ⟨flip_sphere I.sphere I.pure, flip_pure I.sphere.toRegular I.pure, I.conn, I.one, I.num, Both.flip I.ctx I.price, I.sum⟩
theorem letters_low (T : Atlas) (v u : Label) : letters T v (T.nbr v).card u = (T.word v u).map (min · 7) := by
  rw [letters_ring, Atlas.word, List.map_map]; rfl
theorem Input8.slk (tab : TabOk C.t) (I : Input8 T s C N) : Slk T s C :=
  ⟨tab, fun v u e c7 => by rw [deg_low c7, letters_low]; exact I.price.fw v u e⟩
theorem tabOk_Z8 : TabOk Z8.t := fun _ _ _ _ _ _ _ => by rw [val_Z8]; exact Nat.zero_le _
/-- without prices -/
theorem input8_zero (sphere : T.Sphere) (pure : T.Pure) (conn : Linked (relation T) (support (relation T)))
    (one : ∃ v, (T.nbr v).card = 8 ∧ ∀ z, z ≠ v → (T.nbr z).card ≤ 7)
    (num : ∀ k, 4 ≤ k → k ≤ 7 → (univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0) : Input8 T (fun _ => 0) Z8 N :=
  ⟨sphere, pure, conn, one, num, ⟨fun _ _ _ => (val_Z8 _ _ _).le, fun _ _ _ => (val_Z8 _ _ _).le⟩, by simp⟩
theorem lone_of {v : Label} (v8 : (T.nbr v).card = 8) (one : ∃ v, (T.nbr v).card = 8 ∧ ∀ z, z ≠ v → (T.nbr z).card ≤ 7) : Lone T v := fun z hz => by
  obtain ⟨w, w8, le⟩ := one
  have a : z = w := by by_contra k; have := le z k; omega
  have b : v = w := by by_contra k; have := le v k; omega
  exact ⟨a.trans b.symm, a ▸ w8⟩
/-- the numbers of the labels -/
theorem Input8.cnt (I : Input8 T s C N) : ∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = cn (up N) k := fun k h4 h7 => by
  obtain ⟨v, v8, le⟩ := I.one
  rcases Nat.lt_or_ge k 7 with l | l
  · have e : cn (up N) k = N.getD (k - 4) 0 := by
      obtain rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 := by omega
      all_goals rfl
    rw [e, ← I.num k h4 h7]; unfold Gen.num
    refine congrArg Finset.card (filter_congr fun z _ => ?_)
    unfold deg; omega
  · obtain rfl : k = 7 := by omega
    have e : cn (up N) 7 = N.getD 3 0 + 1 := rfl
    rw [e, ← I.num 7 h4 h7]; unfold Gen.num
    have s : (univ.filter fun z => deg T z = 7) = insert v (univ.filter fun z => (T.nbr z).card = 7) := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_insert]; unfold deg
      by_cases zv : z = v
      · subst zv; rw [v8]; simp
      · have := le z zv; simp only [zv, false_or]; omega
    convert congrArg Finset.card s using 1
    rw [card_insert_of_notMem (by simp [v8])]

/-- A star around the vertex of degree 8 needs at most as many vertices as there are. -/
theorem Input8.fair (I : Input8 T s C N) {v u : Label} (lone : Lone T v) (v8 : (T.nbr v).card = 8) (e : T.edge v u) : excess N (T.word v u) = false := by
  rw [Bool.eq_false_iff]
  intro x
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp x
  have hd : 4 ≤ d ∧ d ≤ 7 := by simp at hd; omega
  have q := (star_real I.ctx lone (N := Gen.num T) (fun _ _ _ => rfl) e rfl).q d hd.1 hd.2
  have c := lab_card (T.word v u) (Gen.num T) d
  have len : (T.word v u).length = 8 := by simp [Atlas.word, v8]
  have h : N.getD (d - 4) 0 < (if (T.word v u).length = d then 1 else 0) + (T.word v u).count d := Nat.ble_eq.mp h
  rw [if_neg (by omega), zero_add] at h
  have k : (if min (T.word v u).length 7 = d then 1 else 0) + (T.word v u).count d ≤ Gen.num T d := by
    rw [← c, ← q]
    refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
    congr!
  rw [I.cnt d hd.1 hd.2, len] at k
  obtain ⟨h4, h7⟩ := hd
  obtain rfl | rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  all_goals simp only [cn, up, Nat.sub_self, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] at h k
  · split_ifs at k <;> omega
  · split_ifs at k <;> omega
  · split_ifs at k <;> omega
  · rw [if_pos (by norm_num)] at k; omega

/-- the first states of all words of the list are closed, with a start value of the bank that is at most the price of the root -/
def Shuts8 (J : List ℕ → ℕ → Bool) (N : List ℕ) (C : Cls) (R : List (List ℕ)) : Prop := ∀ r ∈ R, ∃ b, b ≤ C.sl 8 r ∧ Closed8 J N C b r
theorem Shuts8.nil : Shuts8 J N C [] := fun _ h => absurd h (by simp)
theorem Shuts8.cons {b : ℕ} {r : List ℕ} {R : List (List ℕ)} (h : Closed8 J N C b r) (hb : Nat.ble b (C.sl 8 r) = true) (H : Shuts8 J N C R) :
    Shuts8 J N C (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨b, Nat.ble_eq.mp hb, h⟩
  · exact H x hx
theorem Shuts8.append {R S : List (List ℕ)} (h : Shuts8 J N C R) (k : Shuts8 J N C S) : Shuts8 J N C (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

/-- **The search with a root of degree 8** -/
theorem roots8_ok {R : List (List ℕ)} (tab : TabOk C.t) (cl : Shuts8 J (up N) C R) (cm : cover C.t C.B N R 8 = true) (I : Input8 T s C N) (no : Never J T)
    (no2 : Never J (Gen.flip T)) : False := by
  have X := I.ctx
  obtain ⟨v, v8, le⟩ := I.one
  have lone := lone_of v8 I.one
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
  have e : T.edge v u := mem_nbr.mp hu
  have has : Has T (T.word v u) := ⟨v, u, e, rfl⟩
  have len : (T.word v u).length = 8 := by simp [Atlas.word, v8]
  have let7 : ∀ d ∈ T.word v u, 4 ≤ d ∧ d ≤ 7 := fun d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    exact ⟨four_le X _, lone.ring X.ht.toRegular e i⟩
  -- a word with 8 letters belongs to the vertex of degree 8
  have low : ∀ {T : Atlas}, Input8 T s C N → ∀ {v u}, T.edge v u → (T.nbr v).card = 8 → C.sl 8 (T.word v u) ≤ s v := fun {T} I {v u} e v8 => by
    have h := I.price.fw v u e
    have m : (T.word v u).map (min · 7) = T.word v u := by
      refine (List.map_congr_left fun d hd => ?_).trans (List.map_id _)
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
      exact min_eq_left ((lone_of v8 I.one).ring I.sphere.toRegular e i)
    rwa [m, v8] at h
  have key : ∀ {T : Atlas}, Input8 T s C N → Never J T → ∀ r ∈ R, r.length = 8 → ¬Has T r := fun {T} I no r hr l ⟨v, u, e, h⟩ => by
    have v8 : (T.nbr v).card = 8 := by rw [← l, ← h]; simp [Atlas.word]
    obtain ⟨b, hb, cl⟩ := cl r hr
    exact cl _ _ I.ctx (I.slk tab) I.cnt no v u (lone_of v8 I.one) e (hb.trans (h ▸ low I e v8)) h
  rcases cover_ok cm (by norm_num) let7 len with h | h | ⟨r, hr, h⟩
  · have h1 := (low I e v8).trans ((single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans I.sum)
    rw [len] at h; exact absurd h (not_lt.mpr h1)
  · rw [I.fair lone v8 e] at h; exact absurd h (by simp)
  · have lr : r.length = 8 := (mem_imgs h).1.symm.trans len
    rcases has.imgs X h with h | h
    · exact key I no r hr lr h
    · exact key I.flip no2 r hr lr h

/-- **The hull is one of the list**, for the test `hullJ` in the form of the unit files. -/
theorem list8 {R : List (List ℕ)} {HH nH : ℕ} {H : ℕ → ℕ → Bool} (tab : TabOk C.t)
    (cl : Shuts8 (orJ (sumJ []) (orJ (nineJ H) (hullJ HH nH))) (up N) C R)
    (cm : cover C.t C.B N R 8 = true) (good : goodHulls HH nH 0 = true) (I : Input8 T s C N)
    (no : ∀ F D, H F D = true → darts 38 F 0 = true → ¬Fit T F ∧ ¬Fit (Gen.flip T) F) : ∃ k < nH, Fit T (hullAt HH k) ∨ Fit (Gen.flip T) (hullAt HH k) := by
  have z : ∀ T : Atlas, Never (sumJ []) T := fun T d w φ h => by
    match d, h with
    | [k, U], h => exact absurd h (by simp [sumJ])
    | [], h => exact absurd h (by simp [sumJ])
    | [_], h => exact absurd h (by simp [sumJ])
    | _ :: _ :: _ :: _, h => exact absurd h (by simp [sumJ])
  exact list_ok good I.ctx fun a b => roots8_ok tab cl cm I ((z _).or ((nineJ_ok fun F D e g => (no F D e g).1).or a)) ((z _).or ((nineJ_ok fun F D e g => (no F D e g).2).or b))

end T21.Gen
#print axioms T21.Gen.list8
