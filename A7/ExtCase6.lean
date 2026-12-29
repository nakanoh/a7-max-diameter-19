module

public import A7.ExtOrbit
public import A7.ExtTable6_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK6 : ∀ s ∈ case6, s.OK := by
  simp only [case6, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl)
  · exact ok0124365
  · exact ok0132546
  · exact ok3520416

theorem extCombined6 : batch case6 [0, 3, 13, 1345] ([296, 368, 377, 388, 391, 1189]) = true :=
  extTable6_0

theorem extResult6 : ExtensionFor case6 := by
  refine ext_cert extOK6 extCombined6 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case6.map Step.g, List.get_mem reps ⟨6, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case6.map Step.g, List.get_mem reps ⟨6, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case6.map Step.g, List.get_mem reps ⟨6, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 13) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case6.map Step.g, List.get_mem reps ⟨6, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1345) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel

end A7
