module

public import A7.ExtOrbit
public import A7.ExtTable9_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK9 : ∀ s ∈ case9, s.OK := by
  simp only [case9, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl)
  · exact ok0124365
  · exact ok1235406

theorem extCombined9 : batch case9 [0, 3, 439, 1801] ([268, 2008]) = true :=
  extTable9_0

theorem extResult9 : ExtensionFor case9 := by
  refine ext_cert extOK9 extCombined9 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case9.map Step.g, List.get_mem reps ⟨9, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case9.map Step.g, List.get_mem reps ⟨9, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case9.map Step.g, List.get_mem reps ⟨9, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 439) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case9.map Step.g, List.get_mem reps ⟨9, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1801) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel

end A7
