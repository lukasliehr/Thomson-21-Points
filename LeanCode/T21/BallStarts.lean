import T21.BallStartDZ
import T21.CmpZ
import T21.BallStartDT
import T21.CmpT
import T21.BallStartDW1
import T21.CmpW1
import T21.BallStartDW2
import T21.CmpW2
import T21.BallStartDV1
import T21.CmpV1
import T21.BallStartDV2
import T21.CmpV2
import T21.BallStartDV3
import T21.CmpV3
import T21.BallStartDV4
import T21.CmpV4
import T21.BallStartDV5
import T21.CmpV5
import T21.BallStartDV6
import T21.CmpV6
import T21.BallStart
import T21.CellEntryBase

/-! **The aligned start of the ten tables.** -/

namespace T21.Start
open T21.Ref T21.Ref.Cert

theorem startZ {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 0).X) ≤ Glue.startR 0) : ∃ Q : V ≃ₗᵢ[ℝ] V, In Z.sd (Q ∘ Y) := by
  have e : tabC CmpZ.tab = (Glue.T 0).X := by rfl
  have r : Glue.startR 0 = ((Z.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpZ.ok rfl rfl rfl Z.ok (by rw [show Z.sd.rn = Glue.startNum 0 from rfl]; norm_num [Glue.startNum]) hY h

theorem startT {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 1).X) ≤ Glue.startR 1) : ∃ Q : V ≃ₗᵢ[ℝ] V, In T.sd (Q ∘ Y) := by
  have e : tabC CmpT.tab = (Glue.T 1).X := by rfl
  have r : Glue.startR 1 = ((T.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpT.ok rfl rfl rfl T.ok (by rw [show T.sd.rn = Glue.startNum 1 from rfl]; norm_num [Glue.startNum]) hY h

theorem startW1 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 2).X) ≤ Glue.startR 2) : ∃ Q : V ≃ₗᵢ[ℝ] V, In W1.sd (Q ∘ Y) := by
  have e : tabC CmpW1.tab = (Glue.T 2).X := by rfl
  have r : Glue.startR 2 = ((W1.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpW1.ok rfl rfl rfl W1.ok (by rw [show W1.sd.rn = Glue.startNum 2 from rfl]; norm_num [Glue.startNum]) hY h

theorem startW2 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 3).X) ≤ Glue.startR 3) : ∃ Q : V ≃ₗᵢ[ℝ] V, In W2.sd (Q ∘ Y) := by
  have e : tabC CmpW2.tab = (Glue.T 3).X := by rfl
  have r : Glue.startR 3 = ((W2.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpW2.ok rfl rfl rfl W2.ok (by rw [show W2.sd.rn = Glue.startNum 3 from rfl]; norm_num [Glue.startNum]) hY h

theorem startV1 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 4).X) ≤ Glue.startR 4) : ∃ Q : V ≃ₗᵢ[ℝ] V, In V1.sd (Q ∘ Y) := by
  have e : tabC CmpV1.tab = (Glue.T 4).X := by rfl
  have r : Glue.startR 4 = ((V1.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpV1.ok rfl rfl rfl V1.ok (by rw [show V1.sd.rn = Glue.startNum 4 from rfl]; norm_num [Glue.startNum]) hY h

theorem startV2 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 5).X) ≤ Glue.startR 5) : ∃ Q : V ≃ₗᵢ[ℝ] V, In V2.sd (Q ∘ Y) := by
  have e : tabC CmpV2.tab = (Glue.T 5).X := by rfl
  have r : Glue.startR 5 = ((V2.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpV2.ok rfl rfl rfl V2.ok (by rw [show V2.sd.rn = Glue.startNum 5 from rfl]; norm_num [Glue.startNum]) hY h

theorem startV3 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 6).X) ≤ Glue.startR 6) : ∃ Q : V ≃ₗᵢ[ℝ] V, In V3.sd (Q ∘ Y) := by
  have e : tabC CmpV3.tab = (Glue.T 6).X := by rfl
  have r : Glue.startR 6 = ((V3.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpV3.ok rfl rfl rfl V3.ok (by rw [show V3.sd.rn = Glue.startNum 6 from rfl]; norm_num [Glue.startNum]) hY h

theorem startV4 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 7).X) ≤ Glue.startR 7) : ∃ Q : V ≃ₗᵢ[ℝ] V, In V4.sd (Q ∘ Y) := by
  have e : tabC CmpV4.tab = (Glue.T 7).X := by rfl
  have r : Glue.startR 7 = ((V4.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpV4.ok rfl rfl rfl V4.ok (by rw [show V4.sd.rn = Glue.startNum 7 from rfl]; norm_num [Glue.startNum]) hY h

theorem startV5 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 8).X) ≤ Glue.startR 8) : ∃ Q : V ≃ₗᵢ[ℝ] V, In V5.sd (Q ∘ Y) := by
  have e : tabC CmpV5.tab = (Glue.T 8).X := by rfl
  have r : Glue.startR 8 = ((V5.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpV5.ok rfl rfl rfl V5.ok (by rw [show V5.sd.rn = Glue.startNum 8 from rfl]; norm_num [Glue.startNum]) hY h

theorem startV6 {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T 9).X) ≤ Glue.startR 9) : ∃ Q : V ≃ₗᵢ[ℝ] V, In V6.sd (Q ∘ Y) := by
  have e : tabC CmpV6.tab = (Glue.T 9).X := by rfl
  have r : Glue.startR 9 = ((V6.sd.rn : ℝ) / 100000) ^ 2 := by rfl
  rw [← e, r] at h
  exact start CmpV6.ok rfl rfl rfl V6.ok (by rw [show V6.sd.rn = Glue.startNum 9 from rfl]; norm_num [Glue.startNum]) hY h

/-- The start data of the table `t`. -/
noncomputable def sds (t : Fin 10) : SD := match t with
  | 0 => Z.sd
  | 1 => T.sd
  | 2 => W1.sd
  | 3 => W2.sd
  | 4 => V1.sd
  | 5 => V2.sd
  | 6 => V3.sd
  | 7 => V4.sd
  | 8 => V5.sd
  | 9 => V6.sd

theorem start_all (t : Fin 10) {Y : Config} (hY : minimizes Y) (h : mass (Y - (Glue.T t).X) ≤ Glue.startR t) : ∃ Q : V ≃ₗᵢ[ℝ] V, In (sds t) (Q ∘ Y) := by
  fin_cases t
  exacts [startZ hY h, startT hY h, startW1 hY h, startW2 hY h, startV1 hY h, startV2 hY h, startV3 hY h, startV4 hY h, startV5 hY h, startV6 hY h]
end T21.Start
#print axioms T21.Start.start_all
