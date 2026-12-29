module

public import A7.ExtOrbit
public import A7.ExtTable8_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK8 : ∀ s ∈ case8, s.OK := by
  simp only [case8, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl)
  · exact ok0124365
  · exact ok1235064

theorem extCombined8 : batch case8 [0, 3, 438, 1442] ([529, 2059]) = true :=
  extTable8_0

theorem extResult8 : ExtensionFor case8 := by
  refine ext_cert extOK8 extCombined8 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case8.map Step.g, List.get_mem reps ⟨8, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case8.map Step.g, List.get_mem reps ⟨8, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case8.map Step.g, List.get_mem reps ⟨8, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 438) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case8.map Step.g, List.get_mem reps ⟨8, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1442) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel

end A7
