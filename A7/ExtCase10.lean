module

public import A7.ExtOrbit
public import A7.ExtTable10_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK10 : ∀ s ∈ case10, s.OK := by
  simp only [case10, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl)
  · exact ok0124365
  · exact ok1352406

theorem extCombined10 : batch case10 [0, 3, 520, 1825] ([8, 268, 367, 1177]) = true :=
  extTable10_0

theorem extResult10 : ExtensionFor case10 := by
  refine ext_cert extOK10 extCombined10 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case10.map Step.g, List.get_mem reps ⟨10, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case10.map Step.g, List.get_mem reps ⟨10, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case10.map Step.g, List.get_mem reps ⟨10, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 520) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case10.map Step.g, List.get_mem reps ⟨10, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1825) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel

end A7
