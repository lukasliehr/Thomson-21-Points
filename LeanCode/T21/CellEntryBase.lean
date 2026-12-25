import T21.CellStartFrame
import T21.BallPhys
namespace T21.Glue
open Ref Ref.Cert
def startNum : Nat → Nat
  | 0 => 24499 | 1 => 23499 | 2 => 22499 | 3 => 21499 | 4 => 18999
  | 5 => 21199 | 6 => 22499 | 7 => 21999 | 8 => 21999 | _ => 22499
noncomputable def startR (t : Fin 10) : ℝ := (startNum t / 100000 : ℝ)^2
theorem entry_frame {t : Fin 10} {Y : Config} {f : ℝ} (fr : Frame f (T t).X) (f0 : 0 ≤ f)
    (hm : startR t ≤ f) (h6 : 12*(T t).G ≤ (2*f-startR t)^2)
    (h1 : (T t).G < f*startR t-(startR t)^2/2)
    (hy : minimizes Y) (hh : (T t).Has Y) : Phys (T t).X (startR t) Y := by
  obtain ⟨σ, hG⟩ := hh
  obtain ⟨Q, _, m1, m2⟩ := align (Y := Y ∘ σ) (T_norm t) fr (fun i => hy.1.2 (σ i))
  refine ⟨σ,Q,?_⟩
  generalize mass (Q ∘ Y ∘ σ - (T t).X) = M at *
  generalize startR t = R at *
  by_contra hc
  have hc := not_le.mp hc
  have a : M ≤ 2*f-R := le_of_sq_le_sq (by linarith) (by nlinarith)
  nlinarith
end T21.Glue
