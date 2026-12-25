import T21.GenState

/-! # The steps of the search on views -/

noncomputable section
open Finset
open scoped Classical
namespace T21.Gen
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : Label → ℕ} {V V' : View} {B B' : List (ℕ × ℕ)} {φ : ℕ → Label} {P : ℕ → Prop}
  {a b c x y β e1 e2 : ℕ} {H rest l1 l2 : List ℕ} {hs os : List (List ℕ)} {v : Label}

/-! ## Final degrees -/

/-- `x` gets the final degree `h`. -/
def View.set (V : View) (x h : ℕ) : View :=
  { V with lab := Function.update V.lab x h, rm := Function.update V.rm x (h - V.kn x), q := Function.update V.q h (V.q h - 1) }

theorem Pre.left (R : Pre T s V β P hs φ) (h4 : 4 ≤ deg T v) (h7 : deg T v ≤ 7)
    (new : ∀ x, V.id x → φ x = v → V.lab x = 0) : 1 ≤ V.q (deg T v) := by
  have := R.q _ h4 h7
  have lt : ((Icc 1 V.n).filter (V.lab · = deg T v)).card < num T (deg T v) := by
    rw [← card_image_of_injOn (f := φ) fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) e]
    refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨hx, e⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← R.lab x (mem_Icc.mp hx) (by omega)]; exact e
    · obtain ⟨x, hx, e⟩ := mem_image.mp (h (mem_filter.mpr ⟨mem_univ v, rfl⟩))
      obtain ⟨hx, k⟩ := mem_filter.mp hx
      have := new x (mem_Icc.mp hx) e
      omega
  omega

theorem Real.kn_le (R : Real T s V β P hs φ) (ht : T.Sphere) (hx : V.id x) : V.kn x ≤ deg T (φ x) := by
  rw [R.kn x hx]; exact R.map.nb_le ht

theorem Real.set (R : Real T s V β P hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ deg T v ∧ deg T v ≤ 7) (hx : V.id x)
    (h0 : V.lab x = 0) : 1 ≤ V.q (deg T (φ x)) ∧ Real T s (V.set x (deg T (φ x))) β P hs φ := by
  have q1 := R.left (reg (φ x)).1 (reg (φ x)).2 fun y hy e => by rw [R.map.inj _ _ hy hx e]; exact h0
  have kle := R.kn_le ht hx
  have d4 := (reg (φ x)).1
  refine ⟨q1, { map := { R.map with }, nd := R.nd, lab := ?_, rm := ?_, labrm := ?_, kn := R.kn, q := ?_, occ := R.occ, bank := R.bank, big := ?_, cover := R.cover }⟩
  · intro y hy h
    by_cases e : y = x
    · subst e; simp [View.set]
    · simp only [View.set, Function.update_of_ne e] at h ⊢; exact R.lab y hy h
  · intro y hy
    by_cases e : y = x
    · subst e; simp only [View.set, Function.update_self]; omega
    · simp only [View.set, Function.update_of_ne e]; exact R.rm y hy
  · intro y hy k h
    by_cases e : y = x
    · subst e; simp only [View.set, Function.update_self]; omega
    · simp only [View.set, Function.update_of_ne e] at h ⊢; exact R.labrm y hy k h
  · intro h h4 h7
    have := R.q h h4 h7
    by_cases e : h = deg T (φ x)
    · have k : (Icc 1 V.n).filter ((V.set x (deg T (φ x))).lab · = h) = insert x ((Icc 1 V.n).filter (V.lab · = h)) := by
        ext y; simp only [mem_filter, mem_insert]; simp only [View.set]
        by_cases yx : y = x
        · subst yx; simp only [Function.update_self, true_or, iff_true]; exact ⟨mem_Icc.mpr hx, e.symm⟩
        · simp only [Function.update_of_ne yx, yx, false_or]
      show (V.set x _).q h + _ = _
      rw [show (V.set x (deg T (φ x))).n = V.n from rfl, k, card_insert_of_notMem (by simp [h0]; omega), e]
      simp only [View.set, Function.update_self]
      rw [e] at this
      omega
    · have k : (Icc 1 V.n).filter ((V.set x (deg T (φ x))).lab · = h) = (Icc 1 V.n).filter (V.lab · = h) := by
        ext y; simp only [mem_filter]; simp only [View.set]
        by_cases yx : y = x
        · subst yx; simp only [Function.update_self, h0]; constructor <;> rintro ⟨_, k⟩ <;> omega
        · simp only [Function.update_of_ne yx]
      show (V.set x _).q h + _ = _
      rw [show (V.set x (deg T (φ x))).n = V.n from rfl, k]
      simp only [View.set, Function.update_of_ne e]
      exact this
  · intro z hz
    obtain ⟨y, iy, ey, py, off, my, ly⟩ := R.big z hz
    refine ⟨y, iy, ey, py, off, my, ?_⟩
    have yx : y ≠ x := by rintro rfl; exact ly h0
    simp only [View.set, Function.update_of_ne yx]; exact ly

/-- A vertex that has left its last hole has its final degree. -/
theorem Real.off (R : Real T s V β P hs φ) (ht : T.Sphere) (hx : V.id x) (px : P x) (h1 : V.occ x = 1) :
    x ∉ hs.flatten ∧ V.kn x = deg T (φ x) ∧ (V.lab x ≠ 0 → V.rm x = 0) := by
  have o := R.occ x (Or.inl px)
  rw [if_pos px, h1] at o
  have off : x ∉ hs.flatten := List.count_eq_zero.mp (by omega)
  have e : V.kn x = deg T (φ x) := by
    rw [R.kn x hx]; exact (R.map.closed ht (R.cover x hx) fun y h => off (flat_right h)).symm
  refine ⟨off, e, fun l => ?_⟩
  have := R.labrm x hx (Or.inl px) l
  have := R.lab x hx l
  omega

/-- `x` is no longer pending. -/
theorem Real.drop (R : Real T s V β P hs φ) (off : x ∉ hs.flatten) :
    Real T s V β (fun y => P y ∧ y ≠ x) hs φ :=
  { R with
    labrm := fun y hy k => R.labrm y hy (k.imp_left And.left)
    big := fun z hz => by
      obtain ⟨y, iy, ey, py, off⟩ := R.big z hz
      exact ⟨y, iy, ey, fun h => py h.1, off⟩
    occ := fun y k => by
      have e : y ≠ x := by rcases k with k | k; exacts [k.2, fun e => off (e ▸ k)]
      rw [R.occ y (k.imp_left And.left)]; simp [e] }
theorem Real.less (R : Real T s V β P hs φ) (px : P x) (h1 : V.occ x ≠ 1) :
    Real T s { V with occ := Function.update V.occ x (V.occ x - 1) } β (fun y => P y ∧ y ≠ x) hs φ :=
  { R with
    map := { R.map with }
    labrm := fun y hy k => R.labrm y hy (k.imp_left And.left)
    big := fun z hz => by
      obtain ⟨y, iy, ey, py, off⟩ := R.big z hz
      exact ⟨y, iy, ey, fun h => py h.1, off⟩
    occ := fun y k => by
      by_cases e : y = x
      · subst e
        have := R.occ y (Or.inl px)
        rw [if_pos px] at this
        simp only [Function.update_self, this]; simp
      · simp only [Function.update_of_ne e]
        rw [R.occ y (k.imp_left And.left)]; simp [e] }

/-! ## The third vertex -/

/-- `V` with the face `a b c`; `o` is the new number of holes of a vertex. -/
def View.face (V : View) (a b c e1 e2 : ℕ) (o : ℕ → ℕ) : View :=
  { V with τ := tri V.τ a b c, kn := fun x => V.kn x + inc a b c e1 e2 x, rm := fun x => V.rm x - inc a b c e1 e2 x, occ := o }
theorem View.face_ok (V : View) (a b c e1 e2 : ℕ) (o : ℕ → ℕ) : Face V (V.face a b c e1 e2 o) a b c e1 e2 :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `Pre.face` for boundaries given as lists -/
theorem Pre.face' (R : Pre T s V β (fun _ => False) hs φ) (ht : T.Sphere) (pure : T.Pure) (hc : V.id c)
    (e : T.turn (φ a) (φ b) = φ c) (ac : a ≠ c) (bc : b ≠ c) (Y : List (ℕ × ℕ)) (e1 e2 : ℕ) (he1 : e1 = 0 ∨ e1 = 1)
    (he2 : e2 = 0 ∨ e2 = 1) (k1 : e1 = 1 → V.τ c b = 0) (k2 : e2 = 1 → V.τ a c = 0)
    (hB : (hs.flatMap ring).Perm ((a, b) :: ((if e1 = 0 then [(b, c)] else []) ++ ((if e2 = 0 then [(c, a)] else []) ++ Y))))
    (hB' : (os.flatMap ring).Perm ((if e1 = 0 then [] else [(c, b)]) ++ ((if e2 = 0 then [] else [(a, c)]) ++ Y)))
    (nd : ∀ H ∈ os, H.Nodup) (o : ℕ → ℕ) (hP : ∀ x, P x → x = a ∨ x = b ∨ x = c)
    (occ : ∀ x, P x ∨ x ∈ os.flatten → o x = os.flatten.count x + if P x then 1 else 0)
    (cov : ∀ x, V.id x → x ≠ c → ∃ y, V.τ x y ≠ 0) (pc : V.lab c ≠ 0 → c ∈ hs.flatten) :
    Real T s (V.face a b c e1 e2 o) β P os φ ∧ ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x := by
  have hab : (a, b) ∈ hs.flatMap ring := hB.mem_iff.mpr (by simp)
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ha, hb⟩ := R.map.bd_id hab
  have eab := ht.rev (R.map.edge _ _ h0').1
  have ab : a ≠ b := fun h => ht.ne eab (congrArg φ h)
  obtain ⟨f1, f2⟩ := R.map.free pure ha hb hc h0 eab e
  have n1 : (c, b) ∉ hs.flatMap ring := fun h => ((R.map.bd _ _).mp h).2 f1
  have n2 : (a, c) ∉ hs.flatMap ring := fun h => ((R.map.bd _ _).mp h).2 f2
  have m1 : (b, c) ∈ hs.flatMap ring ↔ e1 = 0 := by
    refine ⟨fun h => ?_, fun h => hB.mem_iff.mpr (by simp [h])⟩
    rcases he1 with h1 | h1
    · exact h1
    · exact absurd (k1 h1) ((R.map.bd _ _).mp h).2
  have m2 : (c, a) ∈ hs.flatMap ring ↔ e2 = 0 := by
    refine ⟨fun h => ?_, fun h => hB.mem_iff.mpr (by simp [h])⟩
    rcases he2 with h1 | h1
    · exact h1
    · exact absurd (k2 h1) ((R.map.bd _ _).mp h).2
  have N := hB.nodup_iff.mp R.map.nodup
  have memY : ∀ p, p ∈ Y ↔ (p ∈ hs.flatMap ring ∧ p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a)) := by
    intro p
    rw [hB.mem_iff]
    have hY : p ∈ Y → p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a) := by
      intro h
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact (List.nodup_cons.mp N).1 (by simp [h])
      · rintro rfl
        have : e1 = 0 := m1.mp (hB.mem_iff.mpr (by simp [h]))
        simp only [this, if_true] at N
        have := (List.nodup_append.mp (List.nodup_cons.mp N).2).2.2 (b, c) (by simp) (b, c) (by simp [h])
        exact this rfl
      · rintro rfl
        have : e2 = 0 := m2.mp (hB.mem_iff.mpr (by simp [h]))
        simp only [this, if_true] at N
        have := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp N).2).2.1).2.2 (c, a) (by simp) (c, a) (by simp [h])
        exact this rfl
    constructor
    · intro h; exact ⟨by simp [h], hY h⟩
    · rintro ⟨h, n1, n2, n3⟩
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h
      · exact absurd h n1
      · split_ifs at h <;> simp at h; exact absurd h n2
      · split_ifs at h <;> simp at h; exact absurd h n3
      · exact h
  refine R.face ht pure (V.face_ok a b c e1 e2 o) hc hab e ac bc ?_ ?_ nd ?_ ?_ hP occ cov pc
  · rcases he1 with h | h <;> simp [m1, h]
  · rcases he2 with h | h <;> simp [m2, h]
  · rw [hB'.nodup_iff]
    have NY : Y.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp N).2).2.1).2.1
    have u1 : (c, b) ∉ Y := fun h => n1 ((memY _).mp h).1
    have u2 : (a, c) ∉ Y := fun h => n2 ((memY _).mp h).1
    rcases he1 with h | h <;> rcases he2 with h' | h' <;> simp [h, h', NY, u1, u2, ac.symm, ac]
  · intro p
    rw [hB'.mem_iff, List.mem_append, List.mem_append, memY, m1, m2]
    rcases he1 with h | h <;> rcases he2 with h' | h' <;> simp only [h, h', if_true, one_ne_zero, if_false, List.not_mem_nil, List.mem_singleton, not_true, not_false_iff, and_true, and_false, or_false, false_or]
    · exact or_comm
    · exact or_comm
    · constructor
      · rintro (h | h | h); exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
      · rintro (h | h | h); exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

end T21.Gen
