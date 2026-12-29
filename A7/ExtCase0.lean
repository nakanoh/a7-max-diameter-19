module

public import A7.ExtResidual
public import A7.ExtTable0_0
public import A7.ExtTable0_1
public import A7.ExtTable0_2
public import A7.ExtTable0_3
public import A7.ExtTable0_4

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK0 : ∀ s ∈ case0, s.OK := by
  simp only [case0, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl)
  · exact ok0124365
  · exact ok1230546

theorem extCombined0 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] ([30, 68, 77, 104, 107, 118, 140] ++ [143, 145, 200, 221, 226, 280, 283] ++ [328, 347, 368, 377, 382, 388, 391] ++ [460, 463, 472, 475, 512, 515, 523] ++ [529, 534, 551, 569, 575, 577, 582] ++ [622, 644, 670, 672, 680, 683, 704] ++ [710, 788, 797, 808, 828, 831, 865] ++ [870, 897, 923, 926, 933, 938, 945] ++ [965, 968, 971, 994, 996, 999, 1007] ++ [1009, 1042, 1044, 1047, 1052, 1055, 1061] ++ [1066, 1070, 1077, 1172, 1175, 1182, 1217] ++ [1222, 1248, 1283, 1300, 1303, 1361, 1366] ++ [1405, 1410, 1414, 1421, 1426, 1436, 1518] ++ [1532, 1535, 1554, 1576, 1579, 1612, 1640] ++ [1643, 1648, 1672, 1675, 1700, 1710, 1714] ++ [1721, 1726, 1733, 1738, 1760, 1775, 1781] ++ [1786, 1891, 1948, 1951, 1955, 2039, 2059] ++ [2263, 2320, 2459]) = true :=
  batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (extTable0_0) extTable0_1) extTable0_2) extTable0_3) extTable0_4) extTable0_5) extTable0_6) extTable0_7) extTable0_8) extTable0_9) extTable0_10) extTable0_11) extTable0_12) extTable0_13) extTable0_14) extTable0_15) extTable0_16) extTable0_17

theorem extDirect0_41 : Classified reps (pick (row 41 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok41
  decide +kernel

theorem extDirect0_438 : Classified reps (pick (row 438 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok438
  decide +kernel

theorem extDirect0_446 : Classified reps (pick (row 446 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok446
  decide +kernel

theorem extDirect0_453 : Classified reps (pick (row 453 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok453
  decide +kernel

theorem extDirect0_624 : Classified reps (pick (row 624 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok624
  decide +kernel

theorem extDirect0_843 : Classified reps (pick (row 843 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok843
  decide +kernel

theorem extDirect0_881 : Classified reps (pick (row 881 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok881
  decide +kernel

theorem extDirect0_900 : Classified reps (pick (row 900 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok900
  decide +kernel

theorem extDirect0_903 : Classified reps (pick (row 903 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok903
  decide +kernel

theorem extDirect0_1086 : Classified reps (pick (row 1086 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1086
  decide +kernel

theorem extDirect0_1109 : Classified reps (pick (row 1109 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1109
  decide +kernel

theorem extDirect0_1335 : Classified reps (pick (row 1335 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1335
  decide +kernel

theorem extDirect0_1442 : Classified reps (pick (row 1442 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1442
  decide +kernel

theorem extDirect0_1449 : Classified reps (pick (row 1449 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1449
  decide +kernel

theorem extDirect0_1586 : Classified reps (pick (row 1586 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1586
  decide +kernel

theorem extDirect0_1877 : Classified reps (pick (row 1877 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1877
  decide +kernel

theorem extDirect0_1982 : Classified reps (pick (row 1982 :: case0.map Step.g)) := by
  apply ext_direct extOK0 eok1982
  decide +kernel

theorem extResult0 : ExtensionFor case0 := by
  refine ext_cert extOK0 extCombined0 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case0.map Step.g, List.get_mem reps ⟨0, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case0.map Step.g, List.get_mem reps ⟨0, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect0_41
  · refine Or.inr ⟨case0.map Step.g, List.get_mem reps ⟨0, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 433) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect0_438
  · exact extDirect0_446
  · exact extDirect0_453
  · exact extDirect0_624
  · refine Or.inr ⟨case7.map Step.g, List.get_mem reps ⟨7, by decide⟩, ?_⟩
    apply verify_orbit (h := perm7 5 4 6 3 2 1 0) (k := perm7 6 5 4 3 1 0 2) <;> decide +kernel
  · exact extDirect0_843
  · exact extDirect0_881
  · exact extDirect0_900
  · exact extDirect0_903
  · refine Or.inr ⟨case0.map Step.g, List.get_mem reps ⟨0, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1081) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect0_1086
  · exact extDirect0_1109
  · exact extDirect0_1335
  · exact extDirect0_1442
  · exact extDirect0_1449
  · exact extDirect0_1586
  · exact extDirect0_1877
  · exact extDirect0_1982

end A7
