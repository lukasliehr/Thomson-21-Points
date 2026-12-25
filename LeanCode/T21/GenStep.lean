import T21.GenPack

/-! # Soundness of the checker

`St T s w b hs`: the packed state is a part of the triangulation `T`. Every step of the checker keeps such a state: if the
agenda contains one, the next agenda contains one. So an empty last agenda refutes all states of the first one. -/

namespace T21.Gen
open Hull27 Hull27.Atlas Finset

theorem sel_eq {α : Type} (b : Bool) (t e : α) : @Bool.rec (fun _ => α) e t b = if b = true then t else e := by cases b <;> rfl

def Ag.has (G : ℕ → ℕ → List ℕ → Prop) : Ag → Prop
  | .nil => False
  | .cons w b hs r => G w b hs ∨ r.has G

/-- The conditions on the triangulation -/
structure Ctx (T : Atlas) (s : Label → ℕ) (C : Cls) : Prop where
  ht : T.Sphere
  pure : T.Pure
  conn : Linked (relation T) (support (relation T))
  reg : ∀ v, 4 ≤ deg T v ∧ deg T v ≤ 7
  sum : ∑ v, s v ≤ C.B

def St (T : Atlas) (s : Label → ℕ) (w b : ℕ) (hs : List ℕ) : Prop :=
  ∃ V φ Hs, Real T s V b (fun _ => False) Hs φ ∧ Enc w V ∧ hs = Hs.map hole

variable {T : Atlas} {s : Label → ℕ} {C : Cls} {V : View} {φ : ℕ → Label} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag}

/-! ## The rest of the agenda stays -/

theorem has_sel {c : Bool} {t e : Ag} (h1 : t.has G) (h2 : e.has G) : (@Bool.rec (fun _ => Ag) e t c).has G := by
  cases c <;> assumption

theorem cls_tail (hr : r.has G) (hk : ∀ w, (k w).has G) : (cls v w r k).has G :=
  has_sel (has_sel (has_sel (has_sel hr (hk _)) (has_sel (has_sel hr (hk _)) hr)) (has_sel (hk _) hr)) (hk _)
theorem opt_tail {d l m : ℕ} (hr : r.has G) : (opt w x d l m b hs r).has G := has_sel hr (Or.inr hr)
theorem split_tail (hr : r.has G) : (split x w b hs r).has G := by
  have h6 : ∀ d, (split6 w x d b hs r).has G := fun d => opt_tail (opt_tail hr)
  have h5 : ∀ d, (split5 w x d b hs r).has G := fun d => opt_tail (h6 d)
  exact has_sel (has_sel (Or.inr hr) (has_sel (has_sel (opt_tail (h5 _)) (h5 _)) (has_sel (h6 _) (opt_tail hr)))) (Or.inr hr)
theorem bank_tail {T : Tr} {u : ℕ} (hr : r.has G) : (bank T B v u w b hs r).has G :=
  has_sel (has_sel (Or.inr hr) (has_sel (Or.inr hr) hr)) (Or.inr hr)

variable {a c R l i : ℕ}
theorem kidF_tail (hr : r.has G) : (kidF a v c R l os w b r).has G :=
  has_sel (has_sel (cls_tail hr fun _ => Or.inr hr) hr) hr
theorem kidL_tail (hr : r.has G) : (kidL a v c R l os w b r).has G :=
  has_sel (has_sel (cls_tail hr fun _ => Or.inr hr) hr) hr
theorem kidM_tail (hr : r.has G) : (kidM a v c i R l os w b r).has G :=
  has_sel (has_sel (has_sel (Or.inr hr) hr) hr) hr
theorem kidN_tail (hr : r.has G) : (kidN a v c R l os w b r).has G := has_sel (Or.inr hr) hr
theorem mids_tail (hr : r.has G) (n : ℕ) : ∀ i, (mids a v R l os w b r n i).has G := by
  induction n with
  | zero => intro i; exact hr
  | succ n ih => intro i; exact kidM_tail (ih _)
theorem thrA_tail (hr : r.has G) : (thrA a v R l os w b r).has G := kidN_tail (kidF_tail (mids_tail (kidL_tail hr) _ _))
theorem thr3_tail (hr : r.has G) : (thr3 a v R l os w b r).has G :=
  has_sel (has_sel hr (kidF_tail hr)) (has_sel (kidL_tail hr) (thrA_tail hr))
theorem fill_tail (hr : r.has G) (he : e.has G) : (fill a v c os w b r e).has G :=
  has_sel he (cls_tail hr fun _ => cls_tail hr fun _ => cls_tail hr fun _ => Or.inr hr)
theorem thr2_tail (hr : r.has G) (he : e.has G) : (thr2 R l os w b r e).has G :=
  has_sel (thr3_tail hr) (has_sel (fill_tail hr he) he)

/-- the entry with the given index -/
theorem mids_hit {n j : ℕ} (hj : j < n) : ∀ i, (∀ r', (kidM a v (Nat.land (Nat.shiftRight R (i + 8 * j)) 255) (i + 8 * j) R l os w b r').has G) →
    (mids a v R l os w b r n i).has G := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    intro i hit
    cases j with
    | zero => exact hit _
    | succ j =>
      refine kidM_tail (ih (j := j) (by omega) (i + 8) fun r' => ?_)
      rw [show i + 8 + 8 * j = i + 8 * (j + 1) by ring]; exact hit r'

/-! ## Reading the state -/

theorem code_eq (h : ℕ) (h4 : 4 ≤ h) : code h = 8 * (24 + h) := by rw [code, if_neg (by omega)]; omega
theorem at_kn (v : ℕ) : Nat.add 5632 (8 * v) = 8 * (704 + v) := by show 5632 + 8 * v = _; ring
theorem at_rm (v : ℕ) : Nat.add 5888 (8 * v) = 8 * (736 + v) := by show 5888 + 8 * v = _; ring
theorem at_mk (v : ℕ) : Nat.add 6144 (8 * v) = 8 * (768 + v) := by show 6144 + 8 * v = _; ring
theorem at_oc (v : ℕ) : Nat.add 6400 (8 * v) = 8 * (800 + v) := by show 6400 + 8 * v = _; ring
theorem at_th (y x : ℕ) : Nat.add (Nat.mul 32 (8 * y)) (8 * x) = 8 * (32 * y + x) := by show 32 * (8 * y) + 8 * x = _; ring

/-- `V` with the final degree `h` of `x` -/
def View.lbl (V : View) (x h : ℕ) : View :=
  { V with lab := Function.update V.lab x h, q := Function.update V.q h (V.q h - 1) }

/-- A vertex leaves a hole: the state goes on. -/
theorem cls_ok (X : Ctx T s C) (R : Real T s V b P Hs φ) (E : Enc w V) (iv : V.id v) (pv : P v) (r : Ag) (k : ℕ → Ag) :
    ∃ w' V', cls (8 * v) w r k = k w' ∧ Enc w' V' ∧ Real T s V' b (fun y => P y ∧ y ≠ v) Hs φ ∧ V'.n = V.n := by
  obtain ⟨v1, vn⟩ := iv
  have n28 := E.n28
  have o := R.occ v (Or.inl pv)
  rw [if_pos pv] at o
  have eo : Nat.land (Nat.shiftRight w (Nat.add 6400 (8 * v))) 255 = V.occ v := by
    rw [at_oc, by_eq, E.occ v v1 (by omega), if_pos vn]
  have el : Nat.land (Nat.shiftRight w (8 * v)) 255 = code (V.lab v) := by rw [by_eq, E.lab v v1 (by omega)]
  have ek : Nat.land (Nat.shiftRight w (Nat.add 5632 (8 * v))) 255 = 192 + 8 * V.kn v := by
    rw [at_kn, by_eq, E.kn v v1 (by omega), if_pos vn]
  have er : Nat.land (Nat.shiftRight w (Nat.add 5888 (8 * v))) 255 = 255 - 8 * V.rm v := by
    rw [at_rm, by_eq, E.rm v v1 (by omega), if_pos vn]
  unfold cls
  rw [eo, sel_eq, nbeq]
  by_cases o1 : V.occ v = 1
  · obtain ⟨off, kd, rz⟩ := R.off X.ht ⟨v1, vn⟩ pv o1
    rw [if_pos (by simpa using o1)]
    unfold cls1
    rw [el, sel_eq, nbeq, er, ek]
    by_cases l0 : V.lab v = 0
    · rw [if_pos (by simp [l0, code])]
      obtain ⟨d4, d7⟩ := X.reg (φ v)
      obtain ⟨q1, R'⟩ := R.set X.ht X.reg ⟨v1, vn⟩ l0
      have q28 := E.q28 (deg T (φ v))
      have eq : Nat.land (Nat.shiftRight w (8 * cnt (deg T (φ v)))) 255 = 255 - V.q (deg T (φ v)) := by rw [by_eq, E.q _ d4 d7]
      have c0 : cls0 (8 * v) (192 + 8 * V.kn v) w r k = cls00 (8 * v) (192 + 8 * V.kn v) (8 * cnt (deg T (φ v))) w r k := by
        unfold cls0
        rw [kd, sel_eq, nble]
        rcases cnt_or d4 d7 with ⟨h, c⟩ | ⟨h, c⟩
        · rw [c, h, if_neg (by simp)]; rfl
        · rw [if_pos (by simp; omega), c, show 8 * (24 + deg T (φ v)) = 192 + 8 * deg T (φ v) by ring]
      rw [c0]
      unfold cls00
      rw [eq, sel_eq, nbeq, if_neg (by simp; omega)]
      have E' := E.label v1 vn l0 d4 d7 q1 (le_refl (V.rm v))
      rw [Function.update_eq_self, Nat.sub_self, mul_zero, zero_mul, add_zero] at E'
      refine ⟨_, V.lbl v (deg T (φ v)), rfl, ?_, ?_⟩
      · convert E' using 1
        rw [kd]
        show w + Nat.shiftLeft _ _ + Nat.shiftLeft 1 _ = _
        rw [shl, shl]; rfl
      · refine ⟨{ (R'.drop off) with map := { R'.map with }, rm := ?_, labrm := ?_, bank := R'.bank }, rfl⟩
        · intro y hy
          exact R.rm y hy
        · intro y hy k l
          have yv : y ≠ v := by rcases k with k | k; exacts [k.2, fun e => off (e ▸ k)]
          have := R'.labrm y hy (k.imp_left And.left) l
          simp only [View.set, Function.update_of_ne yv] at this
          simp only [View.lbl, Function.update_of_ne yv]
          exact this
    · rw [if_neg (by simp [code, l0])]
      rw [rz l0, sel_eq, nbeq, if_pos (by simp)]
      exact ⟨w, V, rfl, E, R.drop off, rfl⟩
  · rw [if_neg (by simpa using o1)]
    refine ⟨_, _, rfl, ?_, R.less pv o1, rfl⟩
    have := E.one_occ v1 vn (by omega)
    convert this using 1
    show w - Nat.shiftLeft 1 _ = _
    rw [at_oc, shl]


/-! ## A new face -/

theorem Real.none (R : Real T s V b P Hs φ) (h : ∀ x, ¬P x) : Real T s V b (fun _ => False) Hs φ := by
  have : P = fun _ => False := funext fun x => propext (iff_false_intro (h x))
  rwa [this] at R

theorem Real.small {l : List ℕ} (R : Real T s V b P Hs φ) (E : Enc w V) (hl : l ∈ Hs) :
    (∀ x ∈ l, V.id x) ∧ (∀ x ∈ l, x < 32) ∧ l.length ≤ 21 := by
  have h1 : ∀ x ∈ l, V.id x := fun x hx => R.flat_id (List.mem_flatten.mpr ⟨l, hl, hx⟩)
  have n28 := E.n28
  refine ⟨h1, fun x hx => by have := (h1 x hx).2; omega, ?_⟩
  rw [← List.toFinset_card_of_nodup (R.nd l hl)]
  refine le_trans (card_le_card (t := Icc 1 V.n) fun x hx => mem_Icc.mpr (h1 x (List.mem_toFinset.mp hx))) ?_
  simpa using n28

theorem face_eq (w a b c : ℕ) : face w (8 * a) (8 * b) (8 * c) =
    w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c) := by
  show w + Nat.shiftLeft _ (Nat.add (Nat.mul 32 (8 * b)) (8 * a)) + Nat.shiftLeft _ (Nat.add (Nat.mul 32 (8 * c)) (8 * b))
    + Nat.shiftLeft _ (Nat.add (Nat.mul 32 (8 * a)) (8 * c)) = _
  rw [at_th, at_th, at_th, shl, shl, shl]
theorem two_eq_aux (p q i j x : ℕ) : Nat.shiftLeft (Nat.add (Nat.shiftLeft p (8 * i)) (Nat.shiftLeft q (8 * j))) (8 * x) =
    p * 256 ^ (i + x) + q * 256 ^ (j + x) := by
  rw [shl, shl, shl]
  show (p * 256 ^ i + q * 256 ^ j) * 256 ^ x = _
  rw [add_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
theorem three_eq_aux (p q o i j k x : ℕ) : Nat.shiftLeft (Nat.add (Nat.add (Nat.shiftLeft p (8 * i)) (Nat.shiftLeft q (8 * j))) (Nat.shiftLeft o (8 * k))) (8 * x) =
    p * 256 ^ (i + x) + q * 256 ^ (j + x) + o * 256 ^ (k + x) := by
  rw [shl, shl, shl, shl]
  show (p * 256 ^ i + q * 256 ^ j + o * 256 ^ k) * 256 ^ x = _
  rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_add]
theorem two_eq (p q x : ℕ) : Nat.shiftLeft (Nat.add (Nat.shiftLeft p 5632) (Nat.shiftLeft q 5888)) (8 * x) =
    p * 256 ^ (704 + x) + q * 256 ^ (736 + x) := two_eq_aux p q 704 736 x
theorem three_eq (p q o x : ℕ) : Nat.shiftLeft (Nat.add (Nat.add (Nat.shiftLeft p 5632) (Nat.shiftLeft q 5888)) (Nat.shiftLeft o 6400)) (8 * x) =
    p * 256 ^ (704 + x) + q * 256 ^ (736 + x) + o * 256 ^ (800 + x) := three_eq_aux p q o 704 736 800 x

theorem sum1 (F p q x y : ℕ) : F + (p + x) + (q + y) = F + p + q + x + y := by ring
theorem sum2 (F p q r x y z o : ℕ) : F + (p + x) + (q + y) + (r + z + o) = F + p + q + r + x + y + z + o := by ring

theorem inc_le {a b c e1 e2 : ℕ} (A : Apart V a b c) (ha : e2 ≤ V.rm a) (hb : e1 ≤ V.rm b) (hc : e1 + e2 ≤ V.rm c) (x : ℕ) :
    inc a b c e1 e2 x ≤ V.rm x := by
  have := A.ab; have := A.ac; have := A.bc
  unfold inc
  by_cases h1 : x = a
  · subst h1; simp [A.ab, A.ac]; exact ha
  by_cases h2 : x = b
  · subst h2; simp [h1, A.bc]; exact hb
  by_cases h3 : x = c
  · subst h3; simp [h1, h2]; exact hc
  · simp [h1, h2, h3]

/-- `Enc.face` with the bounds taken from the new state -/
theorem Enc.next {a b c e1 e2 o β : ℕ} (E : Enc w V) (X : Ctx T s C) (A : Apart V a b c)
    (R : Real T s (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) β P Hs φ)
    (ha : e2 ≤ V.rm a) (hb : e1 ≤ V.rm b) (hc : e1 + e2 ≤ V.rm c) (ho : V.occ c + o < 256) :
    Enc (Gen.face w (8 * a) (8 * b) (8 * c)
        + (8 * e2) * 256 ^ (704 + a) + (8 * e1) * 256 ^ (704 + b) + (8 * (e1 + e2)) * 256 ^ (704 + c)
        + (8 * e2) * 256 ^ (736 + a) + (8 * e1) * 256 ^ (736 + b) + (8 * (e1 + e2)) * 256 ^ (736 + c)
        + o * 256 ^ (800 + c)) (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) := by
  rw [face_eq]
  exact E.face A.ia A.ib A.ic A.ab A.ac A.bc A.t1 A.t2 A.t3
    (fun x ix => (R.kn_le X.ht (x := x) ix).trans (X.reg _).2) (fun x _ => inc_le A ha hb hc x) ho

theorem full_eq (E : Enc w V) (iv : V.id v) : Nat.land (Nat.shiftRight w (Nat.add 5888 (8 * v))) 255 = 255 - 8 * V.rm v := by
  have := E.n28; have := iv.2
  rw [at_rm, by_eq, E.rm v iv.1 (by omega), if_pos iv.2]
theorem edge_eq {x y : ℕ} (E : Enc w V) (ix : V.id x) (iy : V.id y) :
    Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 (8 * y)) (8 * x))) 255 = 8 * V.τ x y := by
  have := E.n28; have := ix.2; have := iy.2
  rw [at_th, by_eq, E.third x y (by omega) iy.1 (by omega)]

theorem kidF_ok {m : List ℕ} (X : Ctx T s C) (E : Enc w V) (A : Apart V a v c) (t : V.τ a c = 0)
    (R : Real T s (V.face a v c 0 1 V.occ) b (· = v) ((a :: c :: m) :: Os) φ) (ra : 1 ≤ V.rm a) (rc : 1 ≤ V.rm c)
    (oc : V.occ c < 256) (r : Ag) :
    (kidF (8 * a) (8 * v) (8 * c) (enc (a :: v :: c :: m)) (8 * (m.length + 3)) (Os.map hole) w b r).has (St T s) := by
  have n28 := E.n28
  have a27 := A.ia.2; have v27 := A.ib.2
  have E' := E.next (o := 0) (e1 := 0) (e2 := 1) X A (by rw [add_zero, Function.update_eq_self]; exact R) ra (Nat.zero_le _) (by omega) (by omega)
  rw [add_zero (V.occ c), Function.update_eq_self] at E'
  unfold kidF
  rw [full_eq E A.ic, edge_eq E A.ia A.ic, t, sel_eq, nble, if_pos (by have := E.rm7 c A.ic.1 A.ic.2; simp; omega), sel_eq, nbeq, if_pos (by simp)]
  have ew : Nat.add (Nat.add (face w (8 * a) (8 * v) (8 * c)) (Nat.shiftLeft E1 (8 * a))) (Nat.shiftLeft E1 (8 * c)) =
      face w (8 * a) (8 * v) (8 * c)
        + (8 * 1) * 256 ^ (704 + a) + (8 * 0) * 256 ^ (704 + v) + (8 * (0 + 1)) * 256 ^ (704 + c)
        + (8 * 1) * 256 ^ (736 + a) + (8 * 0) * 256 ^ (736 + v) + (8 * (0 + 1)) * 256 ^ (736 + c)
        + 0 * 256 ^ (800 + c) := by
    unfold E1; rw [two_eq, two_eq]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact sum1 _ _ _ _ _
  rw [ew]
  obtain ⟨w', V', e, E2, R2, -⟩ := cls_ok (v := v) X R E' A.ib rfl r _
  rw [e]
  refine Or.inl ⟨V', φ, _, R2.none (fun x h => h.2 h.1), E2, ?_⟩
  rw [List.map_cons]
  refine congrArg (· :: _) ?_
  show Nat.shiftLeft (Nat.shiftRight _ (8 * 2)) (8 * 2) + Nat.shiftLeft (8 * a) (8 * 1) + (8 * (m.length + 3) - 8) = _
  have := enc_div (l := [a, v]) (m := c :: m) (by simp; omega)
  rw [shr, shl, shl, show a :: v :: c :: m = [a, v] ++ c :: m from rfl, show 256 ^ 2 = 256 ^ [a, v].length from rfl, this]
  simp only [hole, enc, List.length_cons, List.length_nil]
  omega

theorem kidL_ok {m : List ℕ} (X : Ctx T s C) (E : Enc w V) (A : Apart V a v c) (t : V.τ c v = 0)
    (R : Real T s (V.face a v c 1 0 V.occ) b (· = a) ((v :: (m ++ [c])) :: Os) φ) (rb : 1 ≤ V.rm v) (rc : 1 ≤ V.rm c)
    (oc : V.occ c < 256) (r : Ag) :
    (kidL (8 * a) (8 * v) (8 * c) (enc (a :: v :: (m ++ [c]))) (8 * (m.length + 3)) (Os.map hole) w b r).has (St T s) := by
  have n28 := E.n28
  have a27 := A.ia.2; have v27 := A.ib.2
  have E' := E.next (o := 0) (e1 := 1) (e2 := 0) X A (by rw [add_zero, Function.update_eq_self]; exact R) (Nat.zero_le _) rb (by omega) (by omega)
  rw [add_zero (V.occ c), Function.update_eq_self] at E'
  unfold kidL
  rw [full_eq E A.ic, edge_eq E A.ic A.ib, t, sel_eq, nble, if_pos (by have := E.rm7 c A.ic.1 A.ic.2; simp; omega), sel_eq, nbeq, if_pos (by simp)]
  have ew : Nat.add (Nat.add (face w (8 * a) (8 * v) (8 * c)) (Nat.shiftLeft E1 (8 * v))) (Nat.shiftLeft E1 (8 * c)) =
      face w (8 * a) (8 * v) (8 * c)
        + (8 * 0) * 256 ^ (704 + a) + (8 * 1) * 256 ^ (704 + v) + (8 * (1 + 0)) * 256 ^ (704 + c)
        + (8 * 0) * 256 ^ (736 + a) + (8 * 1) * 256 ^ (736 + v) + (8 * (1 + 0)) * 256 ^ (736 + c)
        + 0 * 256 ^ (800 + c) := by
    unfold E1; rw [two_eq, two_eq]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact sum1 _ _ _ _ _
  rw [ew]
  obtain ⟨w', V', e, E2, R2, -⟩ := cls_ok (v := a) X R E' A.ia rfl r _
  rw [e]
  refine Or.inl ⟨V', φ, _, R2.none (fun x h => h.2 h.1), E2, ?_⟩
  rw [List.map_cons]
  refine congrArg (· :: _) ?_
  show Nat.shiftLeft (Nat.shiftRight _ (8 * 1)) (8 * 1) + (8 * (m.length + 3) - 8) = _
  have := enc_div (l := [a]) (m := v :: (m ++ [c])) (by simp; omega)
  rw [shr, shl, show a :: v :: (m ++ [c]) = [a] ++ v :: (m ++ [c]) from rfl, show 256 ^ 1 = 256 ^ [a].length from rfl, this]
  simp only [hole, enc, List.length_cons, List.length_nil, List.length_append]
  omega

theorem holeM1 {m1 m2 : List ℕ} (ha : a < 32) (hv : v < 32) (hc : c < 32) (hm : ∀ x ∈ m1, x < 32) :
    Nat.add (Nat.shiftLeft (Nat.mod (Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) 8) (Nat.shiftLeft 1 (8 * (m1.length + 2)))) 8) (8 * (m1.length + 2)) =
      hole (v :: (m1 ++ [c])) := by
  have d1 := enc_div (l := [a]) (m := v :: (m1 ++ c :: m2)) (by simp; omega)
  have d3 := enc_mod (l := v :: (m1 ++ [c])) (m := m2) (by simp; exact ⟨by omega, fun x hx => hx.elim (hm x) (fun e => by omega)⟩)
  have l3 : (v :: (m1 ++ [c])).length = m1.length + 2 := by simp
  have e1 : Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) 8 = enc (v :: (m1 ++ c :: m2)) := (shr _ 1).trans d1
  have e2 : Nat.mod (enc (v :: (m1 ++ c :: m2))) (256 ^ (m1.length + 2)) = enc (v :: (m1 ++ [c])) := by
    rw [← l3, ← d3]; simp; rfl
  rw [e1, shl, one_mul, e2, show Nat.shiftLeft (enc (v :: (m1 ++ [c]))) 8 = enc (v :: (m1 ++ [c])) * 256 from shl _ 1, hole, l3]
  show enc (v :: (m1 ++ [c])) * 256 + 8 * (m1.length + 2) = _
  ring

theorem holeM2 {m1 m2 : List ℕ} (ha : a < 32) (hv : v < 32) (hm : ∀ x ∈ m1, x < 32) :
    Nat.add (Nat.add (Nat.shiftLeft (Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) (8 * (m1.length + 2))) 16) (Nat.shiftLeft (8 * a) 8))
      (Nat.sub (Nat.add (8 * (m1.length + m2.length + 3)) 8) (8 * (m1.length + 2))) = hole (a :: c :: m2) := by
  have d2 := enc_div (l := a :: v :: m1) (m := c :: m2) (by simp; exact ⟨by omega, by omega, hm⟩)
  have e1 : Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) (8 * (m1.length + 2)) = enc (c :: m2) := (shr _ _).trans d2
  rw [e1, show Nat.shiftLeft (enc (c :: m2)) 16 = enc (c :: m2) * 256 ^ 2 from shl _ 2, show Nat.shiftLeft (8 * a) 8 = 8 * a * 256 from shl _ 1]
  show enc (c :: m2) * 256 ^ 2 + 8 * a * 256 + (8 * (m1.length + m2.length + 3) + 8 - 8 * (m1.length + 2)) = _
  simp only [hole, enc, List.length_cons]
  omega

theorem kidM_ok {m1 m2 : List ℕ} (X : Ctx T s C) (E : Enc w V) (A : Apart V a v c) (t1 : V.τ c v = 0) (t2 : V.τ a c = 0)
    (R : Real T s (V.face a v c 1 1 (Function.update V.occ c (V.occ c + 1))) b (fun _ => False) ((v :: (m1 ++ [c])) :: (a :: c :: m2) :: Os) φ)
    (ra : 1 ≤ V.rm a) (rb : 1 ≤ V.rm v) (rc : 2 ≤ V.rm c) (oc : V.occ c < 255) (hm : ∀ x ∈ m1, x < 32) (r : Ag) :
    (kidM (8 * a) (8 * v) (8 * c) (8 * (m1.length + 2)) (enc (a :: v :: (m1 ++ c :: m2))) (8 * (m1.length + m2.length + 3)) (Os.map hole) w b r).has
      (St T s) := by
  have n28 := E.n28
  have a27 := A.ia.2; have v27 := A.ib.2; have c27 := A.ic.2
  have E' := E.next (o := 1) (e1 := 1) (e2 := 1) X A R ra rb rc (by omega)
  unfold kidM
  rw [full_eq E A.ic, edge_eq E A.ia A.ic, edge_eq E A.ic A.ib, t1, t2, sel_eq, nble, if_pos (by have := E.rm7 c A.ic.1 A.ic.2; simp; omega),
    sel_eq, nbeq, if_pos (by simp), sel_eq, if_pos (by simp)]
  have ew : Nat.add (Nat.add (Nat.add (face w (8 * a) (8 * v) (8 * c)) (Nat.shiftLeft E1 (8 * a))) (Nat.shiftLeft E1 (8 * v)))
      (Nat.shiftLeft E2 (8 * c)) =
      face w (8 * a) (8 * v) (8 * c)
        + (8 * 1) * 256 ^ (704 + a) + (8 * 1) * 256 ^ (704 + v) + (8 * (1 + 1)) * 256 ^ (704 + c)
        + (8 * 1) * 256 ^ (736 + a) + (8 * 1) * 256 ^ (736 + v) + (8 * (1 + 1)) * 256 ^ (736 + c)
        + 1 * 256 ^ (800 + c) := by
    unfold E1 E2; rw [two_eq, two_eq, three_eq]
    simp only [mul_one]
    exact sum2 _ _ _ _ _ _ _ _
  rw [ew]
  refine Or.inl ⟨_, φ, _, R, E', ?_⟩
  rw [List.map_cons, List.map_cons, ← holeM1 (a := a) (v := v) (c := c) (m2 := m2) (by omega) (by omega) (by omega) hm, ← holeM2 (a := a) (v := v) (c := c) (m2 := m2) (by omega) (by omega) hm]

end T21.Gen
