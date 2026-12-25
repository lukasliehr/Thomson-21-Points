import T21.HullEulerInequality
namespace T21.Hull27.Atlas.Regular
open Finset
open scoped Classical
noncomputable section
variable {A : Atlas} (r : A.Regular) (hp : A.Pure)

/-- Around the three oriented sides, each monochromatic triangle contributes
three matches. Each other triangle contributes one. -/
def runs (r : A.Regular) (c : Ends A → Bool) (b : Bool) (e : Ends A) : ℕ :=
  if c e=b ∧ c (r.advance (r.advance e))=b then 1 else 0

def complete (r : A.Regular) (c : Ends A → Bool) (b : Bool) (e : Ends A) : ℕ :=
  if c e=b ∧ c (r.advance e)=b ∧ c (r.advance (r.advance e))=b then 1 else 0

theorem sum_runs_bound (c : Ends A → Bool) (b : Bool)
    (uniq : ∀ d e : Ends A,d.val.1=e.val.1 → r.runs c b d=1 → r.runs c b e=1 → d=e) :
    (∑ d,r.runs c b d) ≤ 21 := by
  let S := univ.filter fun d => r.runs c b d=1
  have inj : Set.InjOn (fun d : Ends A => d.val.1) S :=
    fun d hd e he eq => uniq d e eq (mem_filter.mp hd).2 (mem_filter.mp he).2
  have card := (card_image_of_injOn inj).symm.trans_le (card_le_univ _)
  have eq : (∑ d,r.runs c b d)=S.card := by
    have z (d : Ends A) : r.runs c b d = if r.runs c b d=1 then 1 else 0 := by
      unfold runs;split <;> simp
    exact (sum_congr rfl fun d _ => z d).trans (by simp [←sum_filter,S])
  rw [eq]; exact card

include hp in
theorem complete_count (c : Ends A → Bool) (b : Bool) (e : Ends A) (all : r.complete c b e=1) :
    3 ≤ ∑ d,r.complete c b d := by
  let S := ({e,r.advance e,r.advance (r.advance e)}:Finset (Ends A))
  have marks : c e=b ∧ c (r.advance e)=b ∧ c (r.advance (r.advance e))=b := by
    simpa [complete] using all
  have val (d) (mem : d∈S) : r.complete c b d=1 := by
    simp only [S,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> simp [complete,r.advance_three hp,marks.1,marks.2.1,marks.2.2]
  have sz : S.card=3 := by
    have ⟨x,y,z⟩ := r.triangle_vertices hp e
    have ne1 : e≠r.advance e := fun h => x (congrArg (fun d : Ends A => d.val.1) h)
    have ne2 : e≠r.advance (r.advance e) := by
      intro h
      have t := congrArg (fun d : Ends A => d.val.1) h
      change e.val.1=(r.advance (r.advance e)).val.1 at t
      rw [r.advance_twice hp] at t
      exact z t.symm
    have ne3 : r.advance e≠r.advance (r.advance e) := fun h => y (congrArg (fun d : Ends A => d.val.1) h)
    simp [S,ne1,ne2,ne3]
  calc
    3 = ∑ d∈S,r.complete c b d := by rw [sum_congr rfl val];simp [sz]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ S)

include hp in
theorem upper_darts (c : Ends A → Bool)
    (uniq : ∀ b, ∀ d e : Ends A,d.val.1=e.val.1 → r.runs c b d=1 → r.runs c b e=1 → d=e)
    (covered : ∀ b, ∃ d,r.complete c b d=1) :
    Fintype.card (Ends A) ≤ 114 := by
  let W := fun d => r.runs c true d + r.runs c false d
  have inequality (d : Ends A) : W d+W (r.advance d)+W (r.advance (r.advance d)) =
      1+2*r.complete c true d+2*r.complete c false d := by
    dsimp only [W,runs,complete]
    simp only [r.advance_three hp]
    cases h0 : c d <;> cases h1 : c (r.advance d) <;> cases h2 : c (r.advance (r.advance d)) <;> decide
  have bound (b : Bool) : 3≤∑ d,r.complete c b d := by
    obtain ⟨d,ok⟩ := covered b
    exact r.complete_count hp c b d ok
  have limit : (∑ d,W d) ≤ 42 := by
    dsimp only [W];rw [sum_add_distrib]
    exact add_le_add (r.sum_runs_bound c true (uniq true)) (r.sum_runs_bound c false (uniq false))
  have same (f : Ends A → ℕ) : (∑ d,f (r.advance d))=∑ d,f d := Equiv.sum_comp (r.step hp) f
  have sum := Finset.sum_congr (s₁:=univ) rfl (fun i _ => inequality i)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at sum
  rw [same W,same (fun d => W (r.advance d)),same W] at sum
  have := bound true
  have := bound false
  omega

include r hp in
theorem sphere_of_darts (connected : Linked (relation A) (support (relation A))) (upper : Fintype.card (Ends A) ≤ 114) :
    A.Sphere ∧ (∑ i,(A.nbr i).card)=114 := by
  have eq1 := r.face_count hp
  have eq2 := r.edge_count
  have eu := r.euler_ineq hp connected
  refine ⟨⟨r,r.fills hp ?_⟩,?_⟩
  · rw [r.connected_component hp connected];omega
  · rw [total_nbr];omega


end
end T21.Hull27.Atlas.Regular
