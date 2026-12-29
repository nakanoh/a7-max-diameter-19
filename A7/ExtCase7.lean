module

public import A7.ExtOrbit
public import A7.ExtTable7_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK7 : ∀ s ∈ case7, s.OK := by
  simp only [case7, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl)
  · exact ok0124365
  · exact ok0215643
  · exact ok1032456

theorem extCombined7 : batch case7 [0, 3, 68, 71, 372] ([222, 234, 286, 647, 707, 852, 1916] ++ [1919, 2276]) = true :=
  batch_append (extTable7_0) extTable7_1

theorem extResult7 : ExtensionFor case7 := by
  refine ext_cert extOK7 extCombined7 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case7.map Step.g, List.get_mem reps ⟨7, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case7.map Step.g, List.get_mem reps ⟨7, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case7.map Step.g, List.get_mem reps ⟨7, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 68) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case7.map Step.g, List.get_mem reps ⟨7, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 71) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case7.map Step.g, List.get_mem reps ⟨7, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 372) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel

end A7
