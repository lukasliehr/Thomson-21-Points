import T21.Interface

/-! # The facts about a minimizer that the certificates use

Every file after the class bound takes `(h07 : Known)` as its only hypothesis; so the certificates can be built before the files of
the facts themselves. `Known` follows from `S07`: `T21/GenBaseOf.lean`. -/
namespace T21

structure Known : Prop where
  s07 : S07
  s11 : S11
  s15 : S15
  s16 : S16
  s19 : S19
  s23 : S23
  s24a : S24a
  s24c : S24c

end T21
