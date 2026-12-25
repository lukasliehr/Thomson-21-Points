import T21.Model

/-! # The statements about the reference configuration

`S06` (A06 of the blueprint), proved in `T21/RefMain.lean`, and the main theorem in the notation of `T21/Model.lean`. -/

namespace T21
noncomputable section

/-- The critical points of the energy of the reference family in a small box. -/
def Critical (p : Fin 10 → ℝ) : Prop :=
  (∀ k, |p k - (![690824, 623170, 973874, -621340, 976558, 983694, 1004496, 527675, -73094, -69308] : Fin 10 → ℝ) k / 10 ^ 6| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => F (Function.update p k t)) 0 (p k)

/-- Lower ends of intervals of length `10^(-100)` for the parameters and for the energy. -/
def p0 : Fin 10 → ℝ := fun k => (![
  6908236451046371946129368279330540614976576380070116179965839367849868178950932163882624821199530607,
  6231698264498069784374510075629731018189834441325025678092859232215521000959280662736772912827331259,
  9738744366364836528580888371436650653844381000307969676183225535833376702721068385092584971776588470,
  -6213401970768536788904170093190959774771115528287265551580123385555719789601158600611335961921737535,
  9765580200857912054985318398247372839256926196624190548402188087553620147931534390981650951162413412,
  9836944444373658887514309802310087478673250827338115695639751858913531046276662771941817283708395476,
  10044964661565565180466392203818152026688275759996262797692607121151468536197695286185579161922491825,
  5276748522182627775982398169785018240622069927765272872690939716651513698179646053513344488470663694,
  -730937659487824077927059849844019586924701872022444352762679257083709215323951244856123408661414217,
  -693083846629566898724922462387870464583867526589064031313763853409533070384296783456551622787118718] : Fin 10 → ℝ) k / 10 ^ 100
def e0 : ℝ := 1676416223992704410073915893422896312524693343310424314980087730945531568645011905940392227771479956583 / 10 ^ 100

/-- The maps of the symmetry group: changes of the signs of the first two coordinates. -/
def Symm4 (R : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∀ v : V, R v 0 = s * v 0 ∧ R v 1 = t * v 1 ∧ R v 2 = v 2

/-- A06 with the digits of T01. -/
def S06 : Prop := ∃ p : Fin 10 → ℝ, Critical p ∧ (∀ q, Critical q → q = p) ∧
  (∀ k, p0 k < p k ∧ p k < p0 k + 1 / 10 ^ 100) ∧ e0 < F p ∧ F p < e0 + 1 / 10 ^ 100 ∧ admissible (conf p) ∧
  ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf p) = Set.range (conf p) ↔ Symm4 R

/-- The statement of the main theorem (`Showcase.lean`, `Challenge.lean`): `S06`, and the configuration is the unique minimizer
of the energy up to orthogonal maps and relabelling. -/
def Thm21 : Prop := ∃ p : Fin 10 → ℝ, Critical p ∧ (∀ q, Critical q → q = p) ∧
  (∀ k, p0 k < p k ∧ p k < p0 k + 1 / 10 ^ 100) ∧ e0 < F p ∧ F p < e0 + 1 / 10 ^ 100 ∧ admissible (conf p) ∧
  (∀ Y : Config, admissible Y → F p ≤ energy Y ∧ (energy Y = F p ↔ Congruent Y (conf p))) ∧
  ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf p) = Set.range (conf p) ↔ Symm4 R

end
end T21
