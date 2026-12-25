import T21.RefPairs
import T21.TwoS07
import T21.TwoS15
import T21.Basics

/-! All facts of `Known`, without open hypotheses: the separation S07 uses only `Ref.exists_below` (the energy of the reference configuration is
below `U`). -/
namespace T21

theorem known : Known :=
  have h7 : S07 := Two.s07 Ref.exists_below
  known_of h7 (Two.s15 h7 (Two.s19 h7))

end T21
#print axioms T21.known
