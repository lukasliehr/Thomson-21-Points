import T21.GenFlip

/-! # The first state: the star of a root vertex

The root has the label 1 and its neighbours the labels `2 .. h + 1`. `star_st`: if the number `w` passes the check
`encB`, it is the state of the star of every vertex with the word `ds`. -/

namespace T21.Gen
open Hull27 Hull27.Atlas Finset

def nx (h x : ℕ) : ℕ := if x = h + 1 then 2 else x + 1
def pv (h x : ℕ) : ℕ := if x = 2 then h + 1 else x - 1

/-- The state of a star with the degrees `ds` of the neighbours; `N k`: number of vertices of degree `k`. A root of degree 8 has the label 7 and is
marked, so the search never looks at its star; it is counted in `N 7`. -/
def stV (ds : List ℕ) (N : ℕ → ℕ) : View where
  n := ds.length + 1
  τ x y := if y = 1 then (if 2 ≤ x ∧ x ≤ ds.length + 1 then nx ds.length x else 0)
    else if x = 1 then (if 2 ≤ y ∧ y ≤ ds.length + 1 then pv ds.length y else 0)
    else if 2 ≤ y ∧ y ≤ ds.length + 1 ∧ x = nx ds.length y then 1 else 0
  lab x := if x = 1 then min ds.length 7 else ds.getD (x - 2) 0
  kn x := if x = 1 then min ds.length 7 else if 2 ≤ x ∧ x ≤ ds.length + 1 then 3 else 0
  rm x := if x = 1 then 0 else ds.getD (x - 2) 0 - 3
  q k := N k - ((if min ds.length 7 = k then 1 else 0) + ds.count k)
  mark x := if x = 1 ∧ 8 ≤ ds.length then 1 else 0
  occ x := if 2 ≤ x ∧ x ≤ ds.length + 1 then 1 else 0

/-- the byte at `32 r + c` of the number of a state -/
def spec (V : View) (r c : ℕ) : ℕ :=
  if r = 0 then (if c = 0 then 255 - V.q 4 else if c ≤ 28 then code (V.lab c) else 255 - V.q (c - 24))
  else if r ≤ 21 then 8 * V.τ c r
  else if r = 22 then (if c = 0 then 8 * V.n else if c ≤ V.n then 192 + 8 * V.kn c else 0)
  else if r = 23 then (if 1 ≤ c ∧ c ≤ V.n then 255 - 8 * V.rm c else 0)
  else if r = 24 then (if 1 ≤ c ∧ c ≤ 28 then V.mark c else 1)
  else (if 1 ≤ c ∧ c ≤ V.n then V.occ c else 0)
def encB (w : ℕ) (V : View) : Bool :=
  (List.range 26).all fun r => (List.range 32).all fun c => Nat.beq (Nat.land (Nat.shiftRight w (8 * (32 * r + c))) 255) (spec V r c)

theorem encB_ok {w : ℕ} {V : View} (h : encB w V = true) (n28 : V.n ≤ 21) (n1 : 1 ≤ V.n) (bl : V.Blank)
    (lab7 : ∀ x, 1 ≤ x → x ≤ 28 → V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7) (q28 : ∀ h, V.q h ≤ 21)
    (rm7 : ∀ x, 1 ≤ x → x ≤ V.n → V.rm x ≤ 7) : Enc w V := by
  have k : ∀ r < 26, ∀ c < 32, byt w (32 * r + c) = spec V r c := fun r hr c hc => (by_eq _ _).symm.trans
    (Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr)) c (List.mem_range.mpr hc)))
  constructor
  · have := k 22 (by norm_num) 0 (by norm_num); simpa [spec] using this
  · exact n28
  · exact n1
  · exact bl
  · exact lab7
  · intro x h1 h2; have := k 0 (by norm_num) x (by omega)
    rw [spec, if_pos rfl, if_neg (by omega), if_pos h2, mul_zero, zero_add] at this; exact this
  · intro g h4 h7
    rcases cnt_or h4 h7 with ⟨rfl, c⟩ | ⟨h5, c⟩
    · rw [c]; have := k 0 (by norm_num) 0 (by norm_num); simpa [spec] using this
    rw [c]; have := k 0 (by norm_num) (24 + g) (by omega)
    rw [spec, if_pos rfl, if_neg (by omega), if_neg (by omega), mul_zero, zero_add, Nat.add_sub_cancel_left] at this; exact this
  · exact q28
  · intro x y hx y1 y28; have := k y (by omega) x (by omega)
    rw [spec, if_neg (by omega), if_pos y28] at this; exact this
  · intro x h1 h2; have := k 22 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)] at this
    rw [show 704 + x = 32 * 22 + x by ring, this]
  · intro x h1 h2; have := k 23 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at this
    rw [show 736 + x = 32 * 23 + x by ring, this]; split_ifs <;> first | rfl | omega
  · exact rm7
  · intro x h1 h2; have := k 24 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos ⟨h1, h2⟩] at this
    exact this
  · have o : ∀ x < 32, x = 0 ∨ 29 ≤ x → byt w (768 + x) ≠ 0 := fun x h h' => by
      have := k 24 (by norm_num) x h
      rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)] at this
      rw [show 768 + x = 32 * 24 + x by ring, this]; exact one_ne_zero
    exact ⟨o 0 (by norm_num) (Or.inl rfl), fun x h1 h2 => o x (by omega) (Or.inr h1)⟩
  · intro x h1 h2; have := k 25 (by norm_num) x (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rw [show 800 + x = 32 * 25 + x by ring, this]; split_ifs <;> first | rfl | omega

theorem ring_hole {h x y : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 8) : (x, y) ∈ ring (List.range' 2 h) ↔ 2 ≤ x ∧ x ≤ h + 1 ∧ y = nx h x := by
  unfold nx
  interval_cases h <;> simp [List.range', ring, steps] <;> split_ifs <;> omega

theorem count_sum (k : ℕ) (l : List ℕ) : ∑ i ∈ range l.length, (if l.getD i 0 = k then 1 else 0) = l.count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, beq_iff_eq]

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {u v : Label} {N : ℕ → ℕ} {ds : List ℕ} {w : ℕ}

theorem lab_card (ds : List ℕ) (N : ℕ → ℕ) (k : ℕ) :
    ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card = (if min ds.length 7 = k then 1 else 0) + ds.count k := by
  rw [card_filter]
  show ∑ x ∈ Icc 1 (ds.length + 1), (if (if x = 1 then min ds.length 7 else ds.getD (x - 2) 0) = k then 1 else 0) = _
  rw [← count_sum k ds, show Icc 1 (ds.length + 1) = (range (ds.length + 1)).image (· + 1) by
    ext x; simp only [mem_Icc, mem_image, mem_range]; exact ⟨fun h => ⟨x - 1, by omega, by omega⟩, by rintro ⟨y, h, rfl⟩; omega⟩,
    sum_image (by intro a _ b _ h; simpa using h), sum_range_succ', add_comm]
  refine congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_)
  rw [if_neg (show ¬i + 1 + 1 = 1 by omega)]; rfl

/-- `v` is the only vertex of degree more than 7, and its degree is at most 8. -/
def Lone (T : Atlas) (v : Label) : Prop := ∀ z, 7 < (T.nbr z).card → z = v ∧ (T.nbr z).card = 8
theorem Cap.lone (h : Cap T) (v : Label) : Lone T v := fun z k => absurd (h z) (by omega)
theorem Lone.eight (h : Lone T v) : (T.nbr v).card ≤ 8 := by
  by_contra k; have := (h v (by omega)).2; omega
theorem Lone.ring (h : Lone T v) (r : T.Regular) (e : T.edge v u) (i : ℕ) : (T.nbr (T.ringAt v u i)).card ≤ 7 := by
  by_contra k; exact r.ne (ringAt_edge r e i) (h _ (by omega)).1.symm
theorem four_le (X : Ctx T s C) (v : Label) : 4 ≤ (T.nbr v).card := (X.reg v).1.trans (min_le_left _ _)

theorem star_real (X : Ctx T s C) (lone : Lone T v) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = N k) (e : T.edge v u) (hd : T.word v u = ds) :
    Real T s (stV ds N) 0 (fun _ => False) [List.range' 2 ds.length] (fun x => if x = 1 then v else T.ringAt v u (x - 2)) := by
  have r := X.ht.toRegular
  have len : ds.length = (T.nbr v).card := by rw [← hd]; simp [Atlas.word]
  have h4 := four_le X v
  have h7 := lone.eight
  rw [← len] at h4 h7
  obtain ⟨h, hh⟩ : ∃ h, h = ds.length := ⟨_, rfl⟩
  have hw : ∀ i < h, ds.getD i 0 = deg T (T.ringAt v u i) := fun i hi => by
    have : i < (T.word v u).length := by rw [hd]; omega
    subst hd
    rw [List.getD_eq_getElem _ _ this]
    simp only [Atlas.word, List.getElem_map, List.getElem_range]
    exact (deg_low (lone.ring r e i)).symm
  have per : T.ringAt v u h = u := by
    have := ringAt_add_card r e 0; rw [zero_add] at this
    rw [hh, len]; exact this
  -- the faces
  have tri : ∀ i, T.Tri (T.ringAt v u i) v (T.ringAt v u (i + 1)) := fun i => by
    obtain ⟨z, t⟩ := X.pure _ _ (r.rev (ringAt_edge r e i))
    rw [ringAt_succ, t.a.next]; exact t
  set φ : ℕ → Label := fun x => if x = 1 then v else T.ringAt v u (x - 2) with hφ
  have f1 : φ 1 = v := if_pos rfl
  have f2 : ∀ x, 2 ≤ x → φ x = T.ringAt v u (x - 2) := fun x hx => if_neg (by omega)
  have nxr : ∀ x, 2 ≤ x → x ≤ h + 1 → φ (nx h x) = T.ringAt v u (x - 2 + 1) := fun x h1 h2 => by
    unfold nx; split_ifs with k
    · rw [f2 _ le_rfl, show x - 2 + 1 = h by omega, per]; rfl
    · rw [f2 _ (by omega)]; congr 1; omega
  have T3 : ∀ x, 2 ≤ x → x ≤ h + 1 → T.Tri (φ x) (φ 1) (φ (nx h x)) := fun x h1 h2 => by
    rw [nxr x h1 h2, f1, f2 x h1]; exact tri _
  -- the third vertices
  have τ1 : ∀ x y, (stV ds N).τ x y ≠ 0 → (y = 1 ∧ 2 ≤ x ∧ x ≤ h + 1 ∧ (stV ds N).τ x y = nx h x) ∨
      (∃ z, x = 1 ∧ 2 ≤ z ∧ z ≤ h + 1 ∧ y = nx h z ∧ (stV ds N).τ x y = z) ∨ (2 ≤ y ∧ y ≤ h + 1 ∧ x = nx h y ∧ (stV ds N).τ x y = 1) := by
    intro x y k
    simp only [stV, ← hh] at k ⊢
    by_cases a : y = 1
    · rw [if_pos a] at k ⊢
      by_cases b : 2 ≤ x ∧ x ≤ h + 1
      · rw [if_pos b]; exact Or.inl ⟨a, b.1, b.2, rfl⟩
      · rw [if_neg b] at k; exact absurd rfl k
    rw [if_neg a] at k ⊢
    by_cases c : x = 1
    · rw [if_pos c] at k ⊢
      by_cases b : 2 ≤ y ∧ y ≤ h + 1
      · rw [if_pos b]
        exact Or.inr (Or.inl ⟨pv h y, c, by unfold pv; split_ifs <;> omega, by unfold pv; split_ifs <;> omega, by unfold pv nx; split_ifs <;> omega, rfl⟩)
      · rw [if_neg b] at k; exact absurd rfl k
    rw [if_neg c] at k ⊢
    by_cases f : 2 ≤ y ∧ y ≤ h + 1 ∧ x = nx h y
    · rw [if_pos f]; exact Or.inr (Or.inr ⟨f.1, f.2.1, f.2.2, rfl⟩)
    · rw [if_neg f] at k; exact absurd rfl k
  have n2 : ∀ x, 2 ≤ x → x ≤ h + 1 → 2 ≤ nx h x ∧ nx h x ≤ h + 1 ∧ nx h x ≠ x := fun x h1 h2 => by
    unfold nx; split_ifs <;> omega
  have t1 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ x 1 = nx h x := fun x h1 h2 => by
    simp only [stV, ← hh]; rw [if_pos trivial, if_pos ⟨h1, h2⟩]
  have t2 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ 1 (nx h x) = x := fun x h1 h2 => by
    obtain ⟨a, b, -⟩ := n2 x h1 h2
    simp only [stV, ← hh]; rw [if_neg (by omega), if_pos trivial, if_pos ⟨a, b⟩]; unfold pv nx; split_ifs <;> omega
  have t3 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ (nx h x) x = 1 := fun x h1 h2 => by
    obtain ⟨a, b, -⟩ := n2 x h1 h2
    simp only [stV, ← hh]; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2, trivial⟩]
  have ids : ∀ x, (stV ds N).id x ↔ 1 ≤ x ∧ x ≤ h + 1 := fun x => by rw [hh]; rfl
  have inj : ∀ x y, (stV ds N).id x → (stV ds N).id y → φ x = φ y → x = y := by
    intro x y hx hy he
    rw [ids] at hx hy
    have off : ∀ i, T.ringAt v u i ≠ v := fun i k => r.ne (ringAt_edge r e i) k.symm
    by_cases x1 : x = 1 <;> by_cases y1 : y = 1
    · rw [x1, y1]
    · rw [x1, f1, f2 y (by omega)] at he; exact absurd he.symm (off _)
    · rw [y1, f1, f2 x (by omega)] at he; exact absurd he (off _)
    · rw [f2 x (by omega), f2 y (by omega)] at he
      have := ringAt_injOn r e (x₁ := x - 2) (x₂ := y - 2) (by simp; omega) (by simp; omega) he
      omega
  have rng : ∀ x, x ∈ List.range' 2 h ↔ 2 ≤ x ∧ x ≤ h + 1 := fun x => by rw [List.mem_range'_1]; omega
  have labs : ∀ x, (stV ds N).id x → (stV ds N).lab x = deg T (φ x) := by
    intro x hx
    rw [ids] at hx
    show (if x = 1 then min ds.length 7 else ds.getD (x - 2) 0) = _
    split_ifs with k
    · rw [k, f1, len]; rfl
    · rw [f2 x (by omega), hw _ (by omega)]
  have map : Map T (stV ds N) ([List.range' 2 ds.length].flatMap ring) φ := by
    rw [← hh, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨inj, fun x y k => ?_, fun x y k => ?_, fun x y k => ?_, ?_, ?_, fun x y => ?_⟩
    · simp only [ids]
      rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · have := n2 x h1 h2; rw [h3]; omega
      · have := n2 z h1 h2; rw [h3]; omega
      · have := n2 y h1 h2; rw [h3]; omega
    · rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · rw [h3]; exact ⟨(T3 x h1 h2).a.edge, (T3 x h1 h2).a.next⟩
      · rw [h3]; exact ⟨(T3 z h1 h2).b.edge, (T3 z h1 h2).b.next⟩
      · rw [h3]; exact ⟨(T3 y h1 h2).c.edge, (T3 y h1 h2).c.next⟩
    · rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · rw [h3, t2 x h1 h2]
      · rw [h3, t3 z h1 h2]
      · rw [h3, t1 y h1 h2]
    · intro q q1 q2
      have nz1 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ x 1 ≠ 0 := fun x h1 h2 => by rw [t1 x h1 h2]; have := n2 x h1 h2; omega
      have nz2 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ 1 (nx h x) ≠ 0 := fun x h1 h2 => by rw [t2 x h1 h2]; omega
      have a1 : ∀ x, 2 ≤ x → x ≤ h + 1 → q x 1 = q 1 (nx h x) := fun x h1 h2 => by
        have := q1 x 1 (nz1 x h1 h2); rwa [t1 x h1 h2] at this
      have a2 : ∀ x, 2 ≤ x → x ≤ h + 1 → q 1 (nx h x) = q (nx h x) x := fun x h1 h2 => by
        have := q1 1 (nx h x) (nz2 x h1 h2); rwa [t2 x h1 h2] at this
      have a3 : ∀ x, 2 ≤ x → x ≤ h + 1 → q 1 (nx h x) = q (nx h x) 1 := fun x h1 h2 => by
        obtain ⟨a, b, -⟩ := n2 x h1 h2
        exact q2 _ _ (nz2 x h1 h2) (nz1 _ a b)
      have all : ∀ i, i < h → q (i + 2) 1 = q 2 1 := by
        intro i; induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have e1 := (a1 (i + 2) (by omega) (by omega)).trans (a3 (i + 2) (by omega) (by omega))
          have : nx h (i + 2) = i + 1 + 2 := by unfold nx; rw [if_neg (by omega)]
          rw [this] at e1
          rw [← e1]; exact ih (by omega)
      have all' : ∀ x, 2 ≤ x → x ≤ h + 1 → q x 1 = q 2 1 := fun x h1 h2 => by
        have := all (x - 2) (by omega); rwa [show x - 2 + 2 = x by omega] at this
      have one : ∀ x y, (stV ds N).τ x y ≠ 0 → q x y = q 2 1 := fun x y k => by
        rcases τ1 x y k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
        · exact all' x h1 h2
        · rw [← a1 z h1 h2]; exact all' z h1 h2
        · rw [← a2 y h1 h2, ← a1 y h1 h2]; exact all' y h1 h2
      exact fun x y x' y' k k' => (one x y k).trans (one x' y' k').symm
    · exact List.Nodup.of_map Prod.fst (by rw [ring_fst]; exact List.nodup_range')
    · rw [ring_hole (by omega) (by omega)]
      constructor
      · rintro ⟨h1, h2, rfl⟩
        obtain ⟨a, b, c⟩ := n2 x h1 h2
        refine ⟨?_, by rw [t3 x h1 h2]; exact one_ne_zero⟩
        by_contra k
        rcases τ1 _ _ k with ⟨h, -⟩ | ⟨z, h, -⟩ | ⟨-, -, h, -⟩
        · omega
        · omega
        · unfold nx at h; split_ifs at h <;> omega
      · rintro ⟨k0, k⟩
        rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, h3, -⟩
        · exfalso
          have : y = nx h (pv h y) := by unfold nx pv; split_ifs <;> omega
          rw [this, t2 (pv h y) (by unfold pv; split_ifs <;> omega) (by unfold pv; split_ifs <;> omega)] at k0
          unfold pv at k0; split_ifs at k0 <;> omega
        · exfalso
          obtain ⟨a, b, -⟩ := n2 z h1 h2
          rw [t1 _ a b] at k0
          have := n2 _ a b; omega
        · exact ⟨h1, h2, h3⟩
  refine ⟨⟨map, ?_, fun x i _ => labs x i, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩, ?_⟩
  · intro H hH; rw [List.mem_singleton.mp hH]; exact List.nodup_range'
  · intro x i
    rw [← labs x i]
    rw [ids] at i
    show (if x = 1 then min ds.length 7 else ds.getD (x - 2) 0) ≤ (if x = 1 then min ds.length 7 else if _ then 3 else 0) + if x = 1 then 0 else _
    split_ifs <;> omega
  · intro x i hx _
    have hx : 2 ≤ x ∧ x ≤ h + 1 := by simpa [← hh, rng] using hx
    have g4 := (X.reg (φ x)).1
    rw [← labs x i] at g4
    have g4 : 4 ≤ if x = 1 then min ds.length 7 else ds.getD (x - 2) 0 := g4
    show (if x = 1 then min ds.length 7 else if _ then 3 else 0) + (if x = 1 then 0 else _) = if x = 1 then min ds.length 7 else _
    have x1 : ¬x = 1 := by omega
    have x2 : 2 ≤ x ∧ x ≤ ds.length + 1 := by omega
    rw [if_neg x1] at g4
    simp only [if_neg x1, if_pos x2]; omega
  · intro x i
    rw [ids] at i
    show (if x = 1 then min ds.length 7 else if _ then 3 else 0) = _
    have hτ : ∀ y, (stV ds N).id y → (((stV ds N).τ x y ≠ 0 ∨ (stV ds N).τ y x ≠ 0) ↔ if x = 1 then 2 ≤ y else y = 1 ∨ y = nx h x ∨ y = pv h x) := by
      intro y iy
      rw [ids] at iy
      constructor
      · rintro (k | k)
        · rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
          · rw [if_neg (by omega)]; exact Or.inl rfl
          · rw [if_pos rfl]; exact (n2 z h1 h2).1
          · rw [if_neg (by have := n2 y h1 h2; omega)]; right; right; unfold pv nx; split_ifs <;> omega
        · rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
          · rw [if_pos rfl]; exact h1
          · rw [if_neg (by have := n2 z h1 h2; omega)]; exact Or.inl rfl
          · rw [if_neg (by omega)]; exact Or.inr (Or.inl rfl)
      · intro k
        split_ifs at k with x1
        · right; rw [x1, t1 y k iy.2]; have := n2 y k iy.2; omega
        · rcases k with rfl | rfl | rfl
          · left; rw [t1 x (by omega) i.2]; have := n2 x (by omega) i.2; omega
          · right; rw [t3 x (by omega) i.2]; exact one_ne_zero
          · left
            have : x = nx h (pv h x) := by unfold nx pv; split_ifs <;> omega
            have t := t3 (pv h x) (by unfold pv; split_ifs <;> omega) (by unfold pv; split_ifs <;> omega)
            rw [← this] at t; rw [t]; exact one_ne_zero
    by_cases x1 : x = 1
    · rw [if_pos x1]
      have : nb (stV ds N) x = Icc 2 (h + 1) := by
        ext y; rw [mem_nb, mem_Icc]
        constructor
        · rintro ⟨iy, k⟩; rw [hτ y iy, if_pos x1] at k; rw [ids] at iy; exact ⟨k, iy.2⟩
        · rintro ⟨h1, h2⟩
          have iy : (stV ds N).id y := (ids y).mpr ⟨by omega, h2⟩
          exact ⟨iy, by rw [hτ y iy, if_pos x1]; exact h1⟩
      rw [this, Nat.card_Icc]; omega
    · rw [if_neg x1, if_pos (by omega)]
      have : nb (stV ds N) x = {1, nx h x, pv h x} := by
        ext y; rw [mem_nb, mem_insert, mem_insert, mem_singleton]
        constructor
        · rintro ⟨iy, k⟩; rwa [hτ y iy, if_neg x1] at k
        · intro k
          have iy : (stV ds N).id y := by
            rw [ids]; rcases k with rfl | rfl | rfl
            · omega
            · have := n2 x (by omega) i.2; omega
            · unfold pv; split_ifs <;> omega
          exact ⟨iy, by rw [hτ y iy, if_neg x1]; exact k⟩
      suffices c3 : (nb (stV ds N) x).card = 3 by rw [c3]; rfl
      rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · rw [mem_singleton]; unfold nx pv; split_ifs <;> omega
      · rw [mem_insert, mem_singleton]; unfold nx pv; split_ifs <;> omega
  · intro k k4 k7
    have cnt := lab_card ds N k
    have le : ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card ≤ num T k := by
      rw [← card_image_of_injOn (f := φ) fun x hx y hy h => inj x y (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) h]
      refine card_le_card fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      rw [mem_filter]; exact ⟨mem_univ _, by rw [← labs x (mem_Icc.mp h1)]; exact h2⟩
    have e1 : (stV ds N).q k = N k - ((if min ds.length 7 = k then 1 else 0) + ds.count k) := rfl
    rw [cnt] at le
    rw [hN k k4 k7] at le ⊢
    have : (stV ds N).q k + ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card = N k := by rw [e1, cnt]; omega
    convert this using 3
  · rintro x (h | hx)
    · exact h.elim
    have hx : 2 ≤ x ∧ x ≤ h + 1 := by simpa [← hh, rng] using hx
    have : ([List.range' 2 ds.length].flatten.count x) = 1 := by
      rw [List.flatten_singleton]
      exact List.count_eq_one_of_mem List.nodup_range' (by rw [← hh]; exact (rng x).mpr hx)
    rw [this, if_neg not_false]
    show (if 2 ≤ x ∧ x ≤ ds.length + 1 then 1 else 0) = 1
    rw [if_pos (by omega)]
  · intro z hz
    obtain ⟨zv, c8⟩ := lone z hz
    rw [zv] at c8
    refine ⟨1, (ids 1).mpr ⟨le_rfl, by omega⟩, f1.trans zv.symm, not_false, fun k => ?_, ?_, ?_⟩
    · have : 2 ≤ 1 ∧ 1 ≤ h + 1 := by simpa [← hh, rng] using k
      omega
    · show (if 1 = 1 ∧ 8 ≤ ds.length then 1 else 0) ≠ 0
      rw [if_pos ⟨rfl, by omega⟩]; exact one_ne_zero
    · show (if 1 = 1 then min ds.length 7 else ds.getD (1 - 2) 0) ≠ 0
      rw [if_pos rfl]; omega
  · intro x i
    rw [ids] at i
    by_cases x1 : x = 1
    · refine ⟨nx h 2, ?_⟩; rw [x1, t2 2 le_rfl (by omega)]; norm_num
    · refine ⟨1, ?_⟩; rw [t1 x (by omega) i.2]; have := n2 x (by omega) i.2; omega

/-- The star of a vertex has at most as many vertices of degree `k` as the triangulation. -/
theorem star_count (X : Ctx T s C) (cap : Cap T) (e : T.edge v u) (k : ℕ) (k4 : 4 ≤ k) (k7 : k ≤ 7) :
    (if (T.word v u).length = k then 1 else 0) + (T.word v u).count k ≤ num T k := by
  have := (star_real X (cap.lone v) (N := num T) (fun _ _ _ => rfl) e rfl).q k k4 k7
  have c := lab_card (T.word v u) (num T) k
  rw [min_eq_left (by simpa [Atlas.word] using cap v)] at c
  rw [← c, ← this]
  refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
  congr!

/-- The first state of a stage. A vertex of degree 8 as root is marked, so a part `b` of its slack can be in the bank from the beginning. -/
theorem star_st_from (X : Ctx T s C) (lone : Lone T v) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = N k) (e : T.edge v u) (hd : T.word v u = ds)
    (hw : encB w (stV ds N) = true) (h28 : ∀ k, N k ≤ 21) {b : ℕ} (hb : b = 0 ∨ 8 ≤ ds.length ∧ b ≤ s v) : St T s w b [hole (List.range' 2 ds.length)] := by
  have R : Real T s (stV ds N) b (fun _ => False) [List.range' 2 ds.length] (fun x => if x = 1 then v else T.ringAt v u (x - 2)) := by
    refine { star_real X lone hN e hd with bank := ?_ }
    rcases hb with rfl | ⟨l, hb⟩
    · exact Nat.zero_le _
    · have m : (1 : ℕ) ∈ (Icc 1 (stV ds N).n).filter ((stV ds N).mark · ≠ 0) := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by show 1 ≤ ds.length + 1; omega⟩, ?_⟩
        show (if 1 = 1 ∧ 8 ≤ ds.length then 1 else 0) ≠ 0
        rw [if_pos ⟨rfl, l⟩]; exact one_ne_zero
      refine hb.trans (le_trans (le_of_eq ?_) (single_le_sum (f := fun x => s (if x = 1 then v else T.ringAt v u (x - 2))) (fun _ _ => Nat.zero_le _) m))
      simp
  have len : ds.length = (T.nbr v).card := by rw [← hd]; simp [Atlas.word]
  have h4 := four_le X v
  have h7 := lone.eight
  rw [← len] at h4 h7
  have dl : ∀ i < ds.length, 4 ≤ ds.getD i 0 ∧ ds.getD i 0 ≤ 7 := fun i hi => by
    have : i < (T.word v u).length := by rw [hd]; omega
    subst hd
    rw [List.getD_eq_getElem _ _ this]
    simp only [Atlas.word, List.getElem_map]
    exact ⟨four_le X _, lone.ring X.ht.toRegular e _⟩
  have out : ∀ i, ds.length ≤ i → ds.getD i 0 = 0 := fun i hi => List.getD_eq_default _ _ hi
  refine ⟨stV ds N, _, _, R, encB_ok hw (by show ds.length + 1 ≤ 21; omega) (by show 1 ≤ ds.length + 1; omega) ?_ ?_ ?_ ?_, rfl⟩
  · intro x hx
    have hx : ds.length + 1 < x := hx
    refine ⟨?_, ?_, if_neg (by omega)⟩
    · show (if x = 1 then _ else _) = 0; rw [if_neg (by omega)]; exact out _ (by omega)
    · show (if x = 1 then _ else if _ then _ else _) = 0; rw [if_neg (by omega), if_neg (by omega)]
  · intro x h1 h2
    show (if x = 1 then _ else _) = 0 ∨ 4 ≤ (if x = 1 then _ else _) ∧ (if x = 1 then _ else _) ≤ 7
    split_ifs with k
    · exact Or.inr ⟨by omega, by omega⟩
    · by_cases i : x - 2 < ds.length
      · exact Or.inr (dl _ i)
      · exact Or.inl (out _ (by omega))
  · intro k; exact (Nat.sub_le _ _).trans (h28 k)
  · intro x h1 h2
    show (if x = 1 then 0 else ds.getD (x - 2) 0 - 3) ≤ 7
    split_ifs with k
    · omega
    · by_cases i : x - 2 < ds.length
      · have := dl _ i; omega
      · rw [out _ (by omega)]; omega

theorem star_st (X : Ctx T s C) (lone : Lone T v) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = N k) (e : T.edge v u) (hd : T.word v u = ds)
    (hw : encB w (stV ds N) = true) (h28 : ∀ k, N k ≤ 21) : St T s w 0 [hole (List.range' 2 ds.length)] := star_st_from X lone hN e hd hw h28 (Or.inl rfl)

end T21.Gen
