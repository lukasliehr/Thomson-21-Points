import T21.GenWTab
import T21.GenInterface

/-! # Units and roots for the checker with 4 lanes -/

noncomputable section
open Finset
namespace T21.GenW
open T21.Gen CAP
open Hull27 Hull27.Atlas

variable {T : Atlas} {s : ℕ → Label → ℕ} {v0 : Label} {C0 : Gen.Cls} {C : Cls} {w b : ℕ} {hs : List ℕ} {E : List End} {J : List ℕ → ℕ → Bool} {N : List ℕ}

/-- a pending state that is closed for all triangulations and all roots -/
def Closes (C : Cls) (J : List ℕ → ℕ → Bool) (w b : ℕ) (hs : List ℕ) : Prop :=
  ∀ (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label), Ctx T z0 free0 → Slk T s v0 C → Never J T → ¬St T s v0 w b hs
/-- all ends of a unit are closed -/
def Closes.All (C : Cls) (J : List ℕ → ℕ → Bool) (E : List End) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun e _ ih => End.rec (motive := fun _ => Prop) (fun w b hs => Closes C J w b hs ∧ ih) (fun _ => ih) e) E

def EndOk (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label) : End → Prop
  | .st w b hs => ¬St T s v0 w b hs
  | .fin _ => True

theorem Closes.All.ok (X : Ctx T z0 free0) (K : Slk T s v0 C) (no : Never J T) : ∀ {E : List End}, Closes.All C J E → ∀ e ∈ E, EndOk T s v0 e
  | [], _, _, h => absurd h (by simp)
  | .st _ _ _ :: _, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ h.1 T s v0 X K no) fun he => Closes.All.ok X K no h.2 _ he
  | .fin _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => Closes.All.ok (E := E) X K no h _ he

theorem St.shape {φ0 : ℕ → Label} (X : Ctx T z0 C0) (S : St T s v0 w b []) : ∃ φ, Shape T w φ := by
  obtain ⟨V, φ, Hs, R, En, h, -⟩ := S
  exact Gen.St.shape X ⟨V, φ, Hs, R, En, h⟩

theorem hook_ok (X : Ctx T z0 C0) (no : Never J T) (hE : ∀ e ∈ E, EndOk T s v0 e) :
    ∀ i w b hs, hook J E i w b hs = true → ¬St T s v0 w b hs := by
  intro i w b hs h
  have sub : ∀ e ∈ List.drop i E, EndOk T s v0 e := fun e he => hE e (List.mem_of_mem_drop he)
  unfold hook at h
  generalize List.drop i E = D at h sub
  cases D with
  | nil => exact absurd h (by simp)
  | cons e D =>
    have ok := sub e (by simp)
    cases e with
    | st w' b' hs' =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      obtain ⟨h2, h3⟩ := and_iff.mp h2
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqs_ok h3]; exact ok
    | fin d =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      cases hs with
      | nil => exact fun S => let ⟨φ, F⟩ := St.shape (φ0 := fun _ => v0) X S; no d w φ h2 F
      | cons _ _ => exact absurd h1 (by simp [isNil])

/-- **A unit whose ends are closed is closed.** -/
theorem unit_shut {L : List ℕ} (h : (runs C (hook J E) L (.cons w b hs .nil)).done = true) (hE : Closes.All C J E) : Closes C J w b hs :=
  fun _ _ _ X K no S => runs_sound X K (hook_ok X no (hE.ok X K no)) h (Or.inl S)

/-- `r` is the word of the star of `v0`. -/
def Has (T : Atlas) (v0 : Label) (r : List ℕ) : Prop := ∃ u, T.edge v0 u ∧ T.word v0 u = r

/-- No triangulation to which the test never applies has a root with the word `r`. -/
def Closed (C : Cls) (J : List ℕ → ℕ → Bool) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label), Ctx T z0 free0 → Cap T → Slk T s v0 C →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → ¬Has T v0 r

/-- **A root is closed if its first state is closed.** -/
theorem closed_shut {r : List ℕ} {w : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 21)
    (h : Closes C J w 0 [hole (List.range' 2 r.length)]) : Closed C J N r := by
  intro T s v0 X cap K hN no ⟨u, e, hd⟩
  exact h T s v0 X K no (star_st X (cap.lone v0) hN e hd hw h28)

def Shuts (C : Cls) (J : List ℕ → ℕ → Bool) (N : List ℕ) (R : List (List ℕ)) : Prop := ∀ r ∈ R, Closed C J N r
theorem Shuts.nil : Shuts C J N [] := fun _ h => absurd h (by simp)
theorem Shuts.cons {r : List ℕ} {R : List (List ℕ)} (h : Closed C J N r) (H : Shuts C J N R) : Shuts C J N (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem Shuts.append {R S : List (List ℕ)} (h : Shuts C J N R) (k : Shuts C J N S) : Shuts C J N (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

/-! ## Words of the root -/

theorem Has.turn (X : Ctx T z0 C0) {r : List ℕ} {k : ℕ} (h : Has T v0 (r.rotate k)) : Has T v0 r := by
  obtain ⟨u, e, h⟩ := h
  have reg := X.ht.toRegular
  by_cases r0 : r = []
  · subst r0; exact ⟨u, e, by simpa using h⟩
  have len : 0 < r.length := List.length_pos_iff.mpr r0
  refine ⟨T.ringAt v0 u (r.length - k % r.length), ringAt_edge reg e _, ?_⟩
  rw [word_rotate reg e, h, List.rotate_rotate]
  have m := Nat.mod_lt k len
  have d := Nat.div_add_mod k r.length
  rw [show k + (r.length - k % r.length) = r.length * (k / r.length + 1) by rw [Nat.mul_succ]; omega]
  exact List.rotate_length_mul r _

theorem Has.rev (X : Ctx T z0 C0) {r : List ℕ} (h : Has T v0 r.reverse) : Has (Gen.flip T) v0 r := by
  obtain ⟨u, e, h⟩ := h
  obtain ⟨x, a⟩ := X.ht.toRegular.pre e
  refine ⟨x, X.ht.toRegular.rev a.edge, ?_⟩
  rw [word_flip X.pure X.ht.toRegular (X.ht.toRegular.rev a.edge), a.next, h, List.reverse_reverse]

theorem Has.imgs (X : Ctx T z0 C0) {r l : List ℕ} (hl : l ∈ imgs r) (h : Has T v0 l) : Has T v0 r ∨ Has (Gen.flip T) v0 r := by
  unfold Gen.imgs at hl
  obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hl
  have hk := List.mem_range.mp hk
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [turned_eq _ hk.le] at h; exact Or.inl (h.turn X)
  · rw [List.mem_singleton.mp hl, turned_eq _ (by rw [List.length_reverse]; exact hk.le)] at h
    exact Or.inr ((h.turn X).rev X)

end T21.GenW
