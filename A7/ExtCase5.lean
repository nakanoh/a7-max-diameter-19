module

public import A7.ExtOrbit
public import A7.ExtTable5_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK5 : ∀ s ∈ case5, s.OK := by
  simp only [case5, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl)
  · exact ok0124365
  · exact ok0132546
  · exact ok3420156

theorem extCombined5 : batch case5 [0, 3, 13, 1284] ([1355, 1772, 2131]) = true :=
  extTable5_0

theorem extResult5 : ExtensionFor case5 := by
  refine ext_cert extOK5 extCombined5 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case5.map Step.g, List.get_mem reps ⟨5, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case5.map Step.g, List.get_mem reps ⟨5, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case5.map Step.g, List.get_mem reps ⟨5, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 13) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case5.map Step.g, List.get_mem reps ⟨5, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1284) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel

end A7
