import T21.UBridge
namespace T21.Ref.Cell.K.UTrace
noncomputable def asc (f : Nat → Bool) (a : Nat) : Nat → Bool := Nat.rec true (fun n v => v && f (a+n))
theorem asc_join (f : Nat → Bool) (a b c : Nat) :
    (asc f a b && asc f (a+b) c) = asc f a (b+c) := by
  induction c with
  | zero => simp [asc]
  | succ k ih => change (asc f a b && (asc f (a+b) k && f (a+b+k))) = (asc f a (b+k) && f (a+(b+k)));rw [← Bool.and_assoc,ih,Nat.add_assoc]
theorem asc_al (f : Nat → Bool) (n : Nat) : asc f 0 n = al f n := by
  induction n with
  | zero => rfl
  | succ n ih => change (asc f 0 n && f (0+n)) = (f n && al f n);rw [Nat.zero_add,ih,Bool.and_comm]
end T21.Ref.Cell.K.UTrace
