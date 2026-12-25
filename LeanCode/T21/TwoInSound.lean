import T21.TwoInS1
import T21.TwoInS2
import T21.TwoInS6
import T21.TwoInS7
import T21.TwoInCa
import T21.TwoInCb
import T21.TwoInCc

/-! The certificate of S15 is sound. -/
noncomputable section
namespace T21.Two
open Finset Zonal

theorem inn_good : inn.D.Good := good_of inn_base

theorem inn_isOk : inn.Ok := ok_of inn_good inn_data

theorem inn_c0 : 0 ≤ inn.cR := by
  have c : (0 : ℤ) ≤ inn.c := by decide +kernel
  have c : (0 : ℝ) ≤ inn.c := by exact_mod_cast c
  have k := inn_isOk.K0
  rw [Inn.cR]; positivity

theorem inn_sound : inn.Sound where
  good := inn_good
  free := inn_free
  pay := data_pay inn_good inn_data
  vel := data_vel inn_data
  c0 := inn_c0
  freeL := data_free inn_good inn_isOk inn_data
  plane := data_plane inn_good inn_isOk inn_data
  inner := inner_ok inn_good inn_isOk inn_lOk
  corners hY _ _ _ ab := corners_ok inn_good inn_isOk inn_pair hY ab
  opp := inn_opp inn_good inn_isOk
  two := inn_two inn_good inn_isOk
  one := inn_one inn_good inn_isOk

end T21.Two
