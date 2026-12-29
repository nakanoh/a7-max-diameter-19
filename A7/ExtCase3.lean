module

public import A7.ExtResidual
public import A7.ExtTable3_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK3 : ∀ s ∈ case3, s.OK := by
  simp only [case3, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl)
  · exact ok0124365
  · exact ok0351426
  · exact ok1043256

theorem extCombined3 : batch case3 [0, 3, 157, 162, 229, 375, 384, 387, 516, 1105] ([13, 17, 28, 31, 43, 132, 133] ++ [135, 144, 147, 195, 201, 207, 222] ++ [361, 376, 400, 444, 507, 781, 790]) = true :=
  batch_append (batch_append (extTable3_0) extTable3_1) extTable3_2

theorem extDirect3_162 : Classified reps (pick (row 162 :: case3.map Step.g)) := by
  apply ext_direct extOK3 eok162
  decide +kernel

theorem extDirect3_229 : Classified reps (pick (row 229 :: case3.map Step.g)) := by
  apply ext_direct extOK3 eok229
  decide +kernel

theorem extDirect3_375 : Classified reps (pick (row 375 :: case3.map Step.g)) := by
  apply ext_direct extOK3 eok375
  decide +kernel

theorem extDirect3_384 : Classified reps (pick (row 384 :: case3.map Step.g)) := by
  apply ext_direct extOK3 eok384
  decide +kernel

theorem extDirect3_516 : Classified reps (pick (row 516 :: case3.map Step.g)) := by
  apply ext_direct extOK3 eok516
  decide +kernel

theorem extDirect3_1105 : Classified reps (pick (row 1105 :: case3.map Step.g)) := by
  apply ext_direct extOK3 eok1105
  decide +kernel

theorem extResult3 : ExtensionFor case3 := by
  refine ext_cert extOK3 extCombined3 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case3.map Step.g, List.get_mem reps ⟨3, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case3.map Step.g, List.get_mem reps ⟨3, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · refine Or.inr ⟨case3.map Step.g, List.get_mem reps ⟨3, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 157) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect3_162
  · exact extDirect3_229
  · exact extDirect3_375
  · exact extDirect3_384
  · refine Or.inr ⟨case3.map Step.g, List.get_mem reps ⟨3, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 387) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect3_516
  · exact extDirect3_1105

end A7
