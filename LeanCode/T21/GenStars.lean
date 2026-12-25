import T21.ClassMain

/-! # The stars of a class from the check of all words -/
noncomputable section
namespace T21.Cls
open Finset T21.Hull27
open scoped Classical

/-- number of vertices of degree `d + 4` -/
def cn (T : Atlas) (d : ℕ) : ℕ := (univ.filter fun v => dc T v = d).card

/-- At most `n d` vertices of `T` have degree `d + 4`, and all degrees are at most 7. -/
structure Caps (T : Atlas) (n : ℕ → ℕ) : Prop where
  small : ∀ v, dc T v < 4
  num : ∀ d < 4, cn T d ≤ n d

/-- the kernel facts about the words of the degrees `d + 4`, `d ∈ O` -/
structure WordsOK (n : ℕ → ℕ) (O : List ℕ) (D : CT) (Lb B V : ℕ → ℕ) (u : ℕ) (K : ℕ → ℕ) : Prop where
  room : ∀ d ∈ O, ∀ e < 4, n e ≤ byt (K (d + 4)) e + (if d = e then 1 else 0) ∨ d + 4 ≤ byt (K (d + 4)) e
  ok : ∀ d ∈ O, words (leaf D (Lb (d + 4)) (B (d + 4)) (V (d + 4)) u (d + 4)) (K (d + 4)) (d + 4) 0 0 0 = true

variable {T : Atlas} {n : ℕ → ℕ} {O : List ℕ} {D : CT} {Lb B V K : ℕ → ℕ} {w : ℕ}

theorem Caps.mem (c : Caps T n) (h : ∀ d < 4, d ∈ O ∨ n d = 0) (v : Label) : dc T v ∈ O := by
  refine (h _ (c.small v)).resolve_right fun z => ?_
  have a := c.num _ (c.small v)
  have b : 0 < cn T (dc T v) := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  omega

/-- letters of a word: at most as many as vertices of this degree besides the centre -/
theorem cnt_ring (r : T.Regular) (c : Caps T n) {v u : Label} (e : T.edge v u) {d : ℕ} (hd : d < 4) :
    cnt (wd T v u) (T.nbr v).card d + (if dc T v = d then 1 else 0) ≤ n d := by
  have a : cnt (wd T v u) (T.nbr v).card d = ((T.nbr v).filter fun x => dc T x = d).card := by
    have im : ((T.nbr v).filter fun x => dc T x = d) = ((range (T.nbr v).card).filter fun i => dc T (T.ringAt v u i) = d).image (T.ringAt v u) := by
      conv_lhs => rw [← Atlas.ringAt_image r e]
      rw [filter_image]
    rw [im, card_image_of_injOn]
    · rfl
    · exact (Atlas.ringAt_injOn r e).mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)
  refine le_trans ?_ (c.num d hd)
  rw [a, cn]
  have no : v ∉ T.nbr v := fun h => r.ne (Atlas.mem_nbr.mp h) rfl
  split_ifs with h
  · rw [← card_insert_of_notMem (a := v) (s := (T.nbr v).filter fun x => dc T x = d) (by simp [no])]
    refine card_le_card fun x hx => ?_
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · rw [add_zero]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

/-- **All stars pass**, from the check of all words. -/
theorem WordsOK.stars (W : WordsOK n O D Lb B V w K) (r : T.Regular) (c : Caps T n) (mem : ∀ v, dc T v ∈ O) :
    Stars T D Lb B V w := by
  intro v u e
  have h := deg_eq r v
  have ok := W.ok _ (mem v)
  rw [← h] at ok
  have z : pack (fun _ => 0) = 0 := rfl
  rw [← z] at ok
  have s := words_sound (T.nbr v).card 0 0 (fun _ => 0) ok (wd T v u) (fun i _ => c.small _) (fun d hd => by
    rw [zero_add]
    have l : cnt (wd T v u) (T.nbr v).card d ≤ (T.nbr v).card := (card_filter_le _ _).trans_eq (card_range _)
    rcases W.room _ (mem v) d hd with b | b
    · have a := cnt_ring r c e hd
      rw [← h] at b; omega
    · rw [← h] at b; omega)
  rw [zero_add, pow_zero, one_mul] at s
  exact leaf_sound (by have := r.degree v; omega) (fun i _ => c.small _) s

end T21.Cls
#print axioms T21.Cls.WordsOK.stars
