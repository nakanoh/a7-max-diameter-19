module

public import A7.ExtResidual
public import A7.ExtTable2_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK2 : ∀ s ∈ case2, s.OK := by
  simp only [case2, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl)
  · exact ok0124365
  · exact ok0213546
  · exact ok3450216

theorem extCombined2 : batch case2 [0, 3, 8, 61, 65, 66, 1297, 1302, 1356, 1359, 1669, 1776] ([1, 4, 5, 7, 60, 62, 63] ++ [64, 67, 68, 361, 420, 423, 781] ++ [1299, 1303, 1360, 1362]) = true :=
  batch_append (batch_append (extTable2_0) extTable2_1) extTable2_2

theorem extDirect2_8 : Classified reps (pick (row 8 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok8
  decide +kernel

theorem extDirect2_65 : Classified reps (pick (row 65 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok65
  decide +kernel

theorem extDirect2_66 : Classified reps (pick (row 66 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok66
  decide +kernel

theorem extDirect2_1302 : Classified reps (pick (row 1302 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok1302
  decide +kernel

theorem extDirect2_1359 : Classified reps (pick (row 1359 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok1359
  decide +kernel

theorem extDirect2_1669 : Classified reps (pick (row 1669 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok1669
  decide +kernel

theorem extDirect2_1776 : Classified reps (pick (row 1776 :: case2.map Step.g)) := by
  apply ext_direct extOK2 eok1776
  decide +kernel

theorem extResult2 : ExtensionFor case2 := by
  refine ext_cert extOK2 extCombined2 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case2.map Step.g, List.get_mem reps ⟨2, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case2.map Step.g, List.get_mem reps ⟨2, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect2_8
  · refine Or.inr ⟨case2.map Step.g, List.get_mem reps ⟨2, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 61) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect2_65
  · exact extDirect2_66
  · refine Or.inr ⟨case2.map Step.g, List.get_mem reps ⟨2, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1297) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect2_1302
  · refine Or.inr ⟨case2.map Step.g, List.get_mem reps ⟨2, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1356) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect2_1359
  · exact extDirect2_1669
  · exact extDirect2_1776

end A7
