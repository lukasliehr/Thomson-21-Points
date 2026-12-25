import T21.ClassLow
import T21.ClassO00
import T21.ClassO10
import T21.ClassO20
import T21.ClassO30
import T21.ClassO40
import T21.ClassO01
import T21.ClassO11
import T21.ClassO21
import T21.ClassO31
import T21.ClassO41
import T21.ClassO02
import T21.ClassO12
import T21.ClassO22
import T21.ClassO32
import T21.ClassO42

/-! # The hull of a minimizer is a row of `FL`: searches, nine-label tables and class certificates together. -/
noncomputable section
namespace T21
open T21.Gen

/-- **All hulls.** Open: the facts `op` of the hulls that the tables leave. -/
theorem hulls {FL : List ℕ} (h07 : Known) (op : Left.Open FL) : AllRows FL := by
  refine cover h07 (certs h07) fun p hp => ?_
  unfold srch7 at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ClassO00.done h07 op
  · exact ClassO10.done h07 op
  · exact ClassO20.done h07 op
  · exact ClassO30.done h07 op
  · exact ClassO40.done h07
  · exact ClassO01.done h07 op
  · exact ClassO11.done h07 op
  · exact ClassO21.done h07 op
  · exact ClassO31.done h07 op
  · exact ClassO41.done h07
  · exact ClassO02.done h07
  · exact ClassO12.done h07
  · exact ClassO22.done h07
  · exact ClassO32.done h07 op
  · exact ClassO42.done h07
end T21
#print axioms T21.hulls
