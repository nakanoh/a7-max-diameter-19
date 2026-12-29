module

public import A7.ExtResidual
public import A7.ExtTable4_0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK4 : ∀ s ∈ case4, s.OK := by
  simp only [case4, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl)
  · exact ok0124365
  · exact ok1345620

theorem extCombined4 : batch case4 [0, 3, 63, 512, 515, 575, 780, 1374, 1778, 1848, 2208, 2211] ([296, 299, 356, 368, 428, 1164, 1167] ++ [1527, 2033, 2383]) = true :=
  batch_append (extTable4_0) extTable4_1

theorem extDirect4_63 : Classified reps (pick (row 63 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok63
  decide +kernel

theorem extDirect4_515 : Classified reps (pick (row 515 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok515
  decide +kernel

theorem extDirect4_575 : Classified reps (pick (row 575 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok575
  decide +kernel

theorem extDirect4_780 : Classified reps (pick (row 780 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok780
  decide +kernel

theorem extDirect4_1374 : Classified reps (pick (row 1374 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok1374
  decide +kernel

theorem extDirect4_1778 : Classified reps (pick (row 1778 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok1778
  decide +kernel

theorem extDirect4_1848 : Classified reps (pick (row 1848 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok1848
  decide +kernel

theorem extDirect4_2211 : Classified reps (pick (row 2211 :: case4.map Step.g)) := by
  apply ext_direct extOK4 eok2211
  decide +kernel

theorem extResult4 : ExtensionFor case4 := by
  refine ext_cert extOK4 extCombined4 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case4.map Step.g, List.get_mem reps ⟨4, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case4.map Step.g, List.get_mem reps ⟨4, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect4_63
  · refine Or.inr ⟨case4.map Step.g, List.get_mem reps ⟨4, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 512) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect4_515
  · exact extDirect4_575
  · exact extDirect4_780
  · exact extDirect4_1374
  · exact extDirect4_1778
  · exact extDirect4_1848
  · refine Or.inr ⟨case4.map Step.g, List.get_mem reps ⟨4, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 2208) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect4_2211

end A7
