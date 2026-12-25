module
public import T21.GenCheck

/-! # Every star of the root degree has a word of the list, for long lists -/

@[expose] public noncomputable section
namespace T21.Gen
set_option linter.unusedVariables false

/-- number of a word with four letters -/
def nm4 (l : List Nat) : Nat := l.foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) 0
/-- the word that starts one letter later -/
def rot4 (q P : Nat) : Nat := Nat.add (Nat.mul 4 (Nat.mod P q)) (Nat.div P q)
/-- a bit for `P` and the next `n - 1` turned words; `q = 4 ^ (h - 1)` -/
def mark (q : Nat) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ M k => k M)
    fun _ ih P M k => force (Nat.lor M (Nat.shiftLeft 1 P)) fun M' => force (rot4 q P) fun P' => ih P' M' k
/-- a bit for every word of the stars in the list -/
def marks (h q : Nat) (R : List (List Nat)) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun M k => k M)
    (fun r _ ih M k => force (nm4 r) fun P => mark q h P M fun M' => force (nm4 r.reverse) fun P' => mark q h P' M' fun M'' => ih M'' k) R
/-- all words with `n` further letters: `l` the letters so far, last one first, `a` and `b` their numbers with 4 and 5 letters -/
def allw (f : List Nat → Nat → Nat → Bool) : Nat → List Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat → Bool) f fun _ ih l a b =>
    force (Nat.mul 4 a) fun a => force (Nat.mul 5 b) fun b =>
    and (ih (4 :: l) a (Nat.add b 1)) (and (ih (5 :: l) (Nat.add a 1) (Nat.add b 2)) (and (ih (6 :: l) (Nat.add a 2) (Nat.add b 3)) (ih (7 :: l) (Nat.add a 3) (Nat.add b 4))))
def goodR (R : List (List Nat)) (h : Nat) : Bool := R.all fun r => and (Nat.beq r.length h) (r.all fun p => and (Nat.ble 4 p) (Nat.ble p 7))
/-- every possible word with `h` letters and slack at most `B` is a word of the list `R` -/
def cover (t0 : Tr) (B : Nat) (N : List Nat) (R : List (List Nat)) (h : Nat) : Bool :=
  and (goodR R h) (marks h (Nat.pow 4 (Nat.sub h 1)) R 0 fun M => allw (fun l a b => or (Nat.beq (Nat.land (Nat.shiftRight M a) 1) 1) (or (Nat.blt B (entry t0 h b)) (excess N l))) h [] 0 0)

/-- first state of the root word of `V`, compared with the number `w0` of another root word of the same degree -/
def encR (w w0 : Nat) (s : Nat → Nat → Nat) : Bool := (List.range 26).all fun r => Bool.rec
  (Nat.beq (Nat.land (Nat.shiftRight w (Nat.mul 32 (Nat.mul 8 r))) low) (Nat.land (Nat.shiftRight w0 (Nat.mul 32 (Nat.mul 8 r))) low))
  ((List.range 32).all fun c => Nat.beq (Nat.land (Nat.shiftRight w (8 * (32 * r + c))) 255) (s r c)) (or (Nat.beq r 0) (Nat.beq r 23))

end T21.Gen
