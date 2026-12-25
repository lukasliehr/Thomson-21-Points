import T21.CellEntryZ
import T21.CellEntryT
import T21.CellEntryW1
import T21.CellEntryW2
import T21.CellEntryV1
import T21.CellEntryV2
import T21.CellEntryV3
import T21.CellEntryV4
import T21.CellEntryV5
import T21.CellEntryV6
namespace T21.Glue
theorem entry (t : Fin 10) (Y : Config) (hy : minimizes Y) (h : (T t).Has Y) : Phys (T t).X (startR t) Y := by
  obtain ⟨t, ht⟩ := t
  interval_cases t
  exacts [entry_Z hy h, entry_T hy h, entry_W1 hy h, entry_W2 hy h, entry_V1 hy h, entry_V2 hy h, entry_V3 hy h, entry_V4 hy h, entry_V5 hy h, entry_V6 hy h]
end T21.Glue
#print axioms T21.Glue.entry
