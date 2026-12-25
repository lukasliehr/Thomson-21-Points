import T21.GenMap

/-! # States of the search and their steps

`Real T s V b P hs φ`: the state with the data `V`, the bank `b` and the holes `hs` is a part of the triangulation `T`
under the labelling `φ`. `s` is the slack of the vertices of `T`; `P` marks vertices that have just left a hole: their
number of holes is still one too large, and their degree has not been compared yet. -/

noncomputable section
open Finset
open scoped Classical
namespace T21.Gen
open Hull27 Hull27.Atlas

/-- the degree, 7 for all larger degrees -/
def deg (T : Atlas) (v : Label) : ℕ := min (T.nbr v).card 7
/-- all degrees are at most 7 -/
def Cap (T : Atlas) : Prop := ∀ v, (T.nbr v).card ≤ 7
theorem deg_low {T : Atlas} {v : Label} (h : (T.nbr v).card ≤ 7) : deg T v = (T.nbr v).card := min_eq_left h
theorem Cap.deg {T : Atlas} (h : Cap T) (v : Label) : deg T v = (T.nbr v).card := deg_low (h v)
def num (T : Atlas) (h : ℕ) : ℕ := (univ.filter (deg T · = h)).card

/-- known neighbours -/
def nb (V : View) (x : ℕ) : Finset ℕ := (Icc 1 V.n).filter fun y => V.τ x y ≠ 0 ∨ V.τ y x ≠ 0

variable {T : Atlas} {s : Label → ℕ} {V V' : View} {B B' : List (ℕ × ℕ)} {φ : ℕ → Label} {P : ℕ → Prop}
  {a b c x y β e1 e2 : ℕ} {H rest l1 l2 : List ℕ} {hs os : List (List ℕ)}

theorem mem_nb : y ∈ nb V x ↔ V.id y ∧ (V.τ x y ≠ 0 ∨ V.τ y x ≠ 0) := by simp [nb, View.id, and_assoc]

theorem Map.nbr (R : Map T V B φ) (ht : T.Sphere) (h : y ∈ nb V x) : T.edge (φ x) (φ y) := by
  rcases (mem_nb.mp h).2 with h | h
  · exact (R.edge _ _ h).1
  · exact ht.rev (R.edge _ _ h).1

theorem Map.nb_inj (R : Map T V B φ) : Set.InjOn φ (nb V x) := fun _ h _ k e =>
  R.inj _ _ (mem_nb.mp h).1 (mem_nb.mp k).1 e

theorem Map.nb_le' (R : Map T V B φ) (ht : T.Sphere) : (nb V x).card ≤ (T.nbr (φ x)).card := by
  rw [← card_image_of_injOn R.nb_inj]
  refine card_le_card fun v hv => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact mem_nbr.mpr (R.nbr ht hy)

theorem Map.nb_le (R : Map T V B φ) (ht : T.Sphere) : min (nb V x).card 7 ≤ deg T (φ x) := min_le_min_right 7 (R.nb_le' ht)

/-- A covered vertex that is on no hole has no further neighbours. -/
theorem Map.closed' (R : Map T V B φ) (ht : T.Sphere) (cov : ∃ y, V.τ x y ≠ 0) (off : ∀ y, (y, x) ∉ B) :
    (T.nbr (φ x)).card = (nb V x).card := by
  rw [← card_image_of_injOn R.nb_inj]
  refine congrArg card (Subset.antisymm (fun v hv => ?_) fun v hv => ?_)
  · obtain ⟨y, hy⟩ := cov
    have nz {i j} (h : V.τ i j ≠ 0) : i ≠ 0 := Nat.one_le_iff_ne_zero.mp (R.dom _ _ h).1.1
    have all := ht.cycle (φ x) (fun i => ∃ y, φ y = i ∧ V.τ y x ≠ 0) (by
      rintro _ _ ⟨y, rfl, hy⟩
      refine ⟨V.τ y x, (R.edge _ _ hy).2.symm, fun h0 => ?_⟩
      have r := R.rot _ _ hy
      exact off _ ((R.bd _ _).mpr ⟨h0, by rw [r]; exact nz hy⟩))
      (φ (V.τ x y)) (by
        have r := R.rot _ _ hy
        have h1 : V.τ y (V.τ x y) ≠ 0 := by rw [r]; exact nz hy
        have r' := R.rot _ _ h1
        rw [r] at r'
        exact (R.edge _ _ (by rw [r']; exact Nat.one_le_iff_ne_zero.mp (R.dom _ _ hy).2.1.1)).1)
      ⟨_, rfl, by
        have r := R.rot _ _ hy
        have h1 : V.τ y (V.τ x y) ≠ 0 := by rw [r]; exact nz hy
        have r' := R.rot _ _ h1
        rw [r] at r'
        rw [r']; exact Nat.one_le_iff_ne_zero.mp (R.dom _ _ hy).2.1.1⟩
      v (ht.rev (mem_nbr.mp hv))
    obtain ⟨z, rfl, hz⟩ := all
    exact mem_image_of_mem _ (mem_nb.mpr ⟨(R.dom _ _ hz).1, Or.inr hz⟩)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact mem_nbr.mpr (R.nbr ht hy)

theorem Map.closed (R : Map T V B φ) (ht : T.Sphere) (cov : ∃ y, V.τ x y ≠ 0) (off : ∀ y, (y, x) ∉ B) :
    deg T (φ x) = min (nb V x).card 7 := by rw [deg, R.closed' ht cov off]

structure Pre (T : Atlas) (s : Label → ℕ) (V : View) (β : ℕ) (P : ℕ → Prop) (hs : List (List ℕ)) (φ : ℕ → Label) :
    Prop where
  map : Map T V (hs.flatMap ring) φ
  nd : ∀ H ∈ hs, H.Nodup
  lab : ∀ x, V.id x → V.lab x ≠ 0 → V.lab x = deg T (φ x)
  rm : ∀ x, V.id x → deg T (φ x) ≤ V.kn x + V.rm x
  labrm : ∀ x, V.id x → (P x ∨ x ∈ hs.flatten) → V.lab x ≠ 0 → V.kn x + V.rm x = V.lab x
  kn : ∀ x, V.id x → V.kn x = min (nb V x).card 7
  q : ∀ h, 4 ≤ h → h ≤ 7 → V.q h + ((Icc 1 V.n).filter (V.lab · = h)).card = num T h
  occ : ∀ x, P x ∨ x ∈ hs.flatten → V.occ x = hs.flatten.count x + if P x then 1 else 0
  bank : β ≤ ∑ x ∈ (Icc 1 V.n).filter (V.mark · ≠ 0), s (φ x)
  big : ∀ v, 7 < (T.nbr v).card → ∃ x, V.id x ∧ φ x = v ∧ ¬P x ∧ x ∉ hs.flatten ∧ V.mark x ≠ 0 ∧ V.lab x ≠ 0

structure Real (T : Atlas) (s : Label → ℕ) (V : View) (β : ℕ) (P : ℕ → Prop) (hs : List (List ℕ)) (φ : ℕ → Label) :
    Prop extends Pre T s V β P hs φ where
  cover : ∀ x, V.id x → ∃ y, V.τ x y ≠ 0

theorem flat_fst (hs : List (List ℕ)) : (hs.flatMap ring).map Prod.fst = hs.flatten := by
  induction hs with
  | nil => rfl
  | cons H hs ih => simp [List.flatMap_cons, ih, ring_fst]

theorem Pre.mem_flat (h : x ∈ hs.flatten) : ∃ y, (x, y) ∈ hs.flatMap ring := by
  rw [← flat_fst] at h
  obtain ⟨⟨u, v⟩, k, rfl⟩ := List.mem_map.mp h
  exact ⟨v, k⟩
theorem flat_right (h : (x, y) ∈ hs.flatMap ring) : y ∈ hs.flatten := by
  obtain ⟨H, hH, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatten.mpr ⟨H, hH, ring_snd h⟩
theorem flat_left (h : (x, y) ∈ hs.flatMap ring) : x ∈ hs.flatten := by
  rw [← flat_fst]; exact List.mem_map_of_mem (f := Prod.fst) h
theorem Pre.flat_id (R : Pre T s V β P hs φ) (h : x ∈ hs.flatten) : V.id x := by
  obtain ⟨y, h⟩ := Pre.mem_flat h
  exact (R.map.bd_id h).1

/-- Holes may be turned and listed in another order. -/
theorem Real.holes (R : Real T s V β P hs φ) (nd : ∀ H ∈ os, H.Nodup) (p : (hs.flatMap ring).Perm (os.flatMap ring)) :
    Real T s V β P os φ := by
  have f : hs.flatten.Perm os.flatten := by rw [← flat_fst, ← flat_fst]; exact p.map _
  exact { R with
    map := R.map.perm p
    nd := nd
    labrm := fun x i h => R.labrm x i (h.imp_right f.mem_iff.mpr)
    occ := fun x h => by rw [R.occ x (h.imp_right f.mem_iff.mpr), f.count_eq x]
    big := fun v h => by
      obtain ⟨x, i, e, p, off, m⟩ := R.big v h
      exact ⟨x, i, e, p, fun k => off (f.mem_iff.mpr k), m⟩ }

/-! ## One more face -/

def inc (a b c e1 e2 x : ℕ) : ℕ := (if x = a then e2 else 0) + (if x = b then e1 else 0) + (if x = c then e1 + e2 else 0)

/-- `V'` is `V` with the face `a b c` and with the new edges `b c` (`e1 = 1`) and `c a` (`e2 = 1`). -/
structure Face (V V' : View) (a b c e1 e2 : ℕ) : Prop where
  n : V'.n = V.n
  τ : ∀ x y, V'.τ x y = tri V.τ a b c x y
  lab : ∀ x, V.id x → V'.lab x = V.lab x
  mark : ∀ x, V.id x → V'.mark x = V.mark x
  q : ∀ h, 4 ≤ h → h ≤ 7 → V'.q h = V.q h
  kn : ∀ x, V.id x → V'.kn x = V.kn x + inc a b c e1 e2 x
  rm : ∀ x, V.id x → V'.rm x = V.rm x - inc a b c e1 e2 x

theorem nb_face (ids : ∀ x, V'.id x ↔ V.id x) (hτ : ∀ x y, V'.τ x y ≠ 0 ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨
    (x = c ∧ y = a) ∨ V.τ x y ≠ 0) (ha : V.id a) (hb : V.id b) (hc : V.id c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h0' : V.τ b a ≠ 0) : nb V' a = insert c (nb V a) ∧ nb V' b = insert c (nb V b) ∧
    nb V' c = insert a (insert b (nb V c)) ∧ ∀ x, x ≠ a → x ≠ b → x ≠ c → nb V' x = nb V x := by
  have nba : nb V' a = insert c (nb V a) := by
    ext y; simp only [mem_nb, mem_insert, ids, hτ]
    constructor
    · rintro ⟨i, h⟩
      by_cases y = c
      · exact Or.inl ‹_›
      · refine Or.inr ⟨i, ?_⟩
        rcases h with (h | h | h | h) | (h | h | h | h)
        · right; rw [h.2]; exact h0'
        · exact absurd h.1 ab
        · exact absurd h.1 ac
        · exact Or.inl h
        · exact absurd h.2 ab
        · exact absurd h.2 ac
        · exact absurd h.1 ‹_›
        · exact Or.inr h
    · rintro (rfl | ⟨i, h | h⟩)
      · exact ⟨hc, by simp⟩
      · exact ⟨i, Or.inl (Or.inr (Or.inr (Or.inr h)))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have nbb : nb V' b = insert c (nb V b) := by
    ext y; simp only [mem_nb, mem_insert, ids, hτ]
    constructor
    · rintro ⟨i, h⟩
      by_cases y = c
      · exact Or.inl ‹_›
      · refine Or.inr ⟨i, ?_⟩
        rcases h with (h | h | h | h) | (h | h | h | h)
        · exact absurd h.1.symm ab
        · exact absurd h.2 ‹_›
        · exact absurd h.1 bc
        · exact Or.inl h
        · left; rw [h.1]; exact h0'
        · exact absurd h.2 bc
        · exact absurd h.2.symm ab
        · exact Or.inr h
    · rintro (rfl | ⟨i, h | h⟩)
      · exact ⟨hc, by simp⟩
      · exact ⟨i, Or.inl (Or.inr (Or.inr (Or.inr h)))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have nbc : nb V' c = insert a (insert b (nb V c)) := by
    ext y; simp only [mem_nb, mem_insert, ids, hτ]
    constructor
    · rintro ⟨i, h⟩
      by_cases y = a
      · exact Or.inl ‹_›
      by_cases y = b
      · exact Or.inr (Or.inl ‹_›)
      refine Or.inr (Or.inr ⟨i, ?_⟩)
      rcases h with (h | h | h | h) | (h | h | h | h)
      · exact absurd h.1.symm ac
      · exact absurd h.1.symm bc
      · exact absurd h.2 ‹_›
      · exact Or.inl h
      · exact absurd h.1 ‹_›
      · exact absurd h.1 ‹_›
      · exact absurd h.2.symm ac
      · exact Or.inr h
    · rintro (rfl | rfl | ⟨i, h | h⟩)
      · exact ⟨ha, by simp⟩
      · exact ⟨hb, by simp⟩
      · exact ⟨i, Or.inl (Or.inr (Or.inr (Or.inr h)))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have nbo : ∀ x, x ≠ a → x ≠ b → x ≠ c → nb V' x = nb V x := by
    intro x xa xb xc
    ext y; simp only [mem_nb, ids, hτ]
    constructor <;> rintro ⟨i, h⟩ <;> refine ⟨i, ?_⟩ <;> tauto
  exact ⟨nba, nbb, nbc, nbo⟩

set_option maxHeartbeats 600000 in
theorem Pre.face (R : Pre T s V β (fun _ => False) hs φ) (ht : T.Sphere) (pure : T.Pure) (F : Face V V' a b c e1 e2) (hc : V.id c)
    (hab : (a, b) ∈ hs.flatMap ring) (e : T.turn (φ a) (φ b) = φ c) (ac : a ≠ c) (bc : b ≠ c)
    (h1 : e1 = if (b, c) ∈ hs.flatMap ring then 0 else 1) (h2 : e2 = if (c, a) ∈ hs.flatMap ring then 0 else 1)
    (nd : ∀ H ∈ os, H.Nodup) (bnd : (os.flatMap ring).Nodup)
    (h : ∀ p, p ∈ os.flatMap ring ↔ (p ∈ hs.flatMap ring ∧ p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a)) ∨
      (p = (c, b) ∧ (b, c) ∉ hs.flatMap ring) ∨ (p = (a, c) ∧ (c, a) ∉ hs.flatMap ring))
    (hP : ∀ x, P x → x = a ∨ x = b ∨ x = c)
    (occ : ∀ x, P x ∨ x ∈ os.flatten → V'.occ x = os.flatten.count x + if P x then 1 else 0)
    (cov : ∀ x, V.id x → x ≠ c → ∃ y, V.τ x y ≠ 0)
    (pc : V.lab c ≠ 0 → c ∈ hs.flatten) :
    Real T s V' β P os φ ∧ ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x := by
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ha, hb⟩ := R.map.bd_id hab
  have eab := ht.rev (R.map.edge _ _ h0').1
  have ab : a ≠ b := fun h => ht.ne eab (congrArg φ h)
  obtain ⟨f1, f2⟩ := R.map.free pure ha hb hc h0 eab e
  have M := R.map.add pure hc hab eab e ab ac bc bnd h
  have hV : V'.τ = tri V.τ a b c := funext fun x => funext fun y => F.τ x y
  have ids : ∀ x, V'.id x ↔ V.id x := fun x => by rw [View.id, View.id, F.n]
  have M' : Map T V' (os.flatMap ring) φ := by
    refine ⟨fun x y i j => M.inj x y ((ids x).mp i) ((ids y).mp j), fun x y => ?_, fun x y => ?_, fun x y => ?_, ?_, bnd, fun x y => ?_⟩
    · rw [hV, ids, ids, ids]; exact M.dom x y
    · rw [hV]; exact M.edge x y
    · rw [hV]; exact M.rot x y
    · rw [hV]; exact M.join
    · rw [hV]; exact M.bd x y
  have m1 : (b, c) ∈ hs.flatMap ring ↔ V.τ c b ≠ 0 := by rw [R.map.bd]; exact and_iff_right f1
  have m2 : (c, a) ∈ hs.flatMap ring ↔ V.τ a c ≠ 0 := by rw [R.map.bd]; exact and_iff_right f2
  -- the new neighbours
  have a0 := Nat.one_le_iff_ne_zero.mp ha.1
  have b0 := Nat.one_le_iff_ne_zero.mp hb.1
  have c0 := Nat.one_le_iff_ne_zero.mp hc.1
  have hτ : ∀ x y, V'.τ x y ≠ 0 ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) ∨ V.τ x y ≠ 0 := by
    intro x y
    rw [hV]; unfold tri
    split_ifs with k1 k2 k3
    · exact iff_of_true c0 (Or.inl k1)
    · exact iff_of_true a0 (Or.inr (Or.inl k2))
    · exact iff_of_true b0 (Or.inr (Or.inr (Or.inl k3)))
    · tauto
  obtain ⟨nba, nbb, nbc, nbo⟩ := nb_face ids hτ ha hb hc ab ac bc h0'
  have ca : c ∈ nb V a ↔ (c, a) ∈ hs.flatMap ring := by
    rw [m2, mem_nb]; exact ⟨fun h => h.2.resolve_right fun k => k f2, fun h => ⟨hc, Or.inl h⟩⟩
  have cb : c ∈ nb V b ↔ (b, c) ∈ hs.flatMap ring := by
    rw [m1, mem_nb]; exact ⟨fun h => h.2.resolve_left fun k => k f1, fun h => ⟨hc, Or.inr h⟩⟩
  have ac' : a ∈ nb V c ↔ (c, a) ∈ hs.flatMap ring := by
    rw [m2, mem_nb]; exact ⟨fun h => h.2.resolve_left fun k => k f2, fun h => ⟨ha, Or.inr h⟩⟩
  have bc' : b ∈ nb V c ↔ (b, c) ∈ hs.flatMap ring := by
    rw [m1, mem_nb]; exact ⟨fun h => h.2.resolve_right fun k => k f1, fun h => ⟨hb, Or.inl h⟩⟩
  have low : ∀ x, x = a ∨ x = b ∨ x = c → (T.nbr (φ x)).card ≤ 7 := by
    intro x hx
    by_contra k
    obtain ⟨y, iy, ey, -, off, -, ly⟩ := R.big (φ x) (by omega)
    have ix : V.id x := by rcases hx with rfl | rfl | rfl; exacts [ha, hb, hc]
    have yx := R.map.inj _ _ iy ix ey
    rw [yx] at off ly
    rcases hx with h | h | h
    · rw [h] at off; exact off (flat_left hab)
    · rw [h] at off; exact off (flat_right hab)
    · rw [h] at off ly; exact off (pc ly)
  have kn' : ∀ x, V.id x → V'.kn x = min (nb V' x).card 7 := by
    intro x i
    by_cases hx : x = a ∨ x = b ∨ x = c
    swap
    · rw [not_or, not_or] at hx
      rw [F.kn x i, R.kn x i, nbo x hx.1 hx.2.1 hx.2.2]
      unfold inc
      rw [if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2]; rfl
    rw [F.kn x i, R.kn x i, min_eq_left ((R.map.nb_le' ht).trans (low x hx)), min_eq_left ((M'.nb_le' ht).trans (low x hx))]
    unfold inc
    by_cases xa : x = a
    · subst xa
      rw [nba, card_insert_eq_ite, if_pos rfl, if_neg ab, if_neg ac, h2]
      simp only [ca]; split_ifs <;> rfl
    by_cases xb : x = b
    · subst xb
      rw [nbb, card_insert_eq_ite, if_neg xa, if_pos rfl, if_neg bc, h1]
      simp only [cb]; split_ifs <;> rfl
    by_cases xc : x = c
    · subst xc
      rw [nbc, card_insert_eq_ite, card_insert_eq_ite, if_neg xa, if_neg xb, if_pos rfl, h1, h2]
      simp only [mem_insert, ac', bc', ab, false_or]; split_ifs <;> omega
    · rw [nbo x xa xb xc, if_neg xa, if_neg xb, if_neg xc]; rfl
  have room : ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x := by
    intro x i
    have k := M'.nb_le ht (x := x)
    rw [← kn' x i, F.kn x i] at k
    have := R.rm x i
    omega
  have flat : ∀ x, x ∈ os.flatten → x = a ∨ x = b ∨ x = c ∨ x ∈ hs.flatten := by
    intro x hx
    obtain ⟨y, hy⟩ := Pre.mem_flat hx
    rcases (h _).mp hy with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · exact Or.inr (Or.inr (Or.inr (flat_left k)))
    · exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst k)))
    · exact Or.inl (congrArg Prod.fst k)
  refine ⟨⟨⟨M', nd, ?_, ?_, ?_, fun x i => kn' x ((ids x).mp i), ?_, occ, ?_, ?_⟩, ?_⟩, room⟩
  · intro x i
    rw [ids] at i
    rw [F.lab x i]; exact R.lab x i
  · intro x i
    rw [ids] at i
    have := room x i
    rw [F.kn x i, F.rm x i]
    have := R.rm x i
    omega
  · intro x i hx
    rw [ids] at i
    rw [F.lab x i, F.kn x i, F.rm x i]
    intro l
    have k1 := room x i
    have k2 := R.labrm x i (Or.inr (by
      have fa := flat_left hab
      have fb := flat_right hab
      rcases hx with hx | hx
      · rcases hP x hx with rfl | rfl | rfl
        · exact fa
        · exact fb
        · exact pc l
      · rcases flat x hx with rfl | rfl | rfl | hx
        · exact fa
        · exact fb
        · exact pc l
        · exact hx)) l
    omega
  · intro k h4 h7
    have e : (Icc 1 V.n).filter (V'.lab · = k) = (Icc 1 V.n).filter (V.lab · = k) :=
      filter_congr fun x hx => by rw [F.lab x (mem_Icc.mp hx)]
    rw [F.q k h4 h7, F.n, e]
    exact R.q k h4 h7
  · have e : (Icc 1 V.n).filter (V'.mark · ≠ 0) = (Icc 1 V.n).filter (V.mark · ≠ 0) :=
      filter_congr fun x hx => by rw [F.mark x (mem_Icc.mp hx)]
    rw [F.n, e]
    exact R.bank
  · intro z hz
    obtain ⟨y, iy, ey, -, off, my, ly⟩ := R.big z hz
    have na : ¬(y = a ∨ y = b ∨ y = c) := fun h => by have := low y h; rw [ey] at this; omega
    refine ⟨y, (ids y).mpr iy, ey, fun h => na (hP y h), fun h => ?_, by rw [F.mark y iy]; exact my, by rw [F.lab y iy]; exact ly⟩
    rcases flat y h with h | h | h | h
    exacts [na (.inl h), na (.inr (.inl h)), na (.inr (.inr h)), off h]
  · intro x i
    rw [ids] at i
    by_cases xc : x = c
    · exact ⟨a, (hτ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨xc, rfl⟩)))⟩
    · obtain ⟨y, hy⟩ := cov x i xc
      exact ⟨y, (hτ _ _).mpr (Or.inr (Or.inr (Or.inr hy)))⟩

end T21.Gen
