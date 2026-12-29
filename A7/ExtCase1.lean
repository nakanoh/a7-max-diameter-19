module

public import A7.ExtResidual
public import A7.ExtTable1_0
public import A7.ExtTable1_1
public import A7.ExtTable1_2
public import A7.ExtTable1_3
public import A7.ExtTable1_4
public import A7.ExtTable1_5
public import A7.ExtTable1_6

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extOK1 : ∀ s ∈ case1, s.OK := by
  simp only [case1, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl)
  · exact ok0124365
  · exact ok3450216

theorem extCombined1 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] ([1, 4, 5, 7, 53, 60, 62] ++ [63, 64, 67, 68, 150, 152, 154] ++ [163, 164, 175, 176, 211, 212, 213] ++ [220, 223, 232, 235, 272, 317, 332] ++ [361, 365, 370, 420, 423, 428, 431] ++ [435, 446, 464, 467, 473, 478, 493] ++ [496, 498, 506, 511, 514, 517, 522] ++ [532, 554, 560, 561, 565, 570, 580] ++ [583, 589, 594, 605, 610, 614, 621] ++ [631, 641, 646, 667, 668, 671, 674] ++ [681, 689, 700, 703, 781, 785, 790] ++ [793, 796, 798, 806, 812, 813, 818] ++ [825, 830, 837, 855, 865, 870, 883] ++ [893, 914, 926, 931, 934, 941, 946] ++ [952, 955, 980, 983, 985, 990, 1000] ++ [1003, 1037, 1042, 1048, 1057, 1062, 1152] ++ [1156, 1159, 1160, 1189, 1194, 1213, 1218] ++ [1219, 1250, 1257, 1296, 1298, 1299, 1300] ++ [1303, 1304, 1305, 1307, 1357, 1358, 1360] ++ [1361, 1362, 1363, 1365, 1366, 1401, 1405] ++ [1410, 1520, 1522, 1523, 1544, 1578, 1601] ++ [1607, 1659, 1664, 1675, 1697, 1703, 1712] ++ [1721, 1722, 1780, 1906, 1940, 1943, 1967] ++ [2021, 2026, 2063, 2074, 2084, 2087, 2098] ++ [2159, 2243, 2300, 2387, 2398, 2446, 2507]) = true :=
  batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (batch_append (extTable1_0) extTable1_1) extTable1_2) extTable1_3) extTable1_4) extTable1_5) extTable1_6) extTable1_7) extTable1_8) extTable1_9) extTable1_10) extTable1_11) extTable1_12) extTable1_13) extTable1_14) extTable1_15) extTable1_16) extTable1_17) extTable1_18) extTable1_19) extTable1_20) extTable1_21) extTable1_22) extTable1_23) extTable1_24

theorem extDirect1_8 : Classified reps (pick (row 8 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok8
  decide +kernel

theorem extDirect1_65 : Classified reps (pick (row 65 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok65
  decide +kernel

theorem extDirect1_66 : Classified reps (pick (row 66 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok66
  decide +kernel

theorem extDirect1_412 : Classified reps (pick (row 412 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok412
  decide +kernel

theorem extDirect1_665 : Classified reps (pick (row 665 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok665
  decide +kernel

theorem extDirect1_773 : Classified reps (pick (row 773 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok773
  decide +kernel

theorem extDirect1_1024 : Classified reps (pick (row 1024 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1024
  decide +kernel

theorem extDirect1_1302 : Classified reps (pick (row 1302 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1302
  decide +kernel

theorem extDirect1_1359 : Classified reps (pick (row 1359 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1359
  decide +kernel

theorem extDirect1_1669 : Classified reps (pick (row 1669 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1669
  decide +kernel

theorem extDirect1_1674 : Classified reps (pick (row 1674 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1674
  decide +kernel

theorem extDirect1_1776 : Classified reps (pick (row 1776 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1776
  decide +kernel

theorem extDirect1_1779 : Classified reps (pick (row 1779 :: case1.map Step.g)) := by
  apply ext_direct extOK1 eok1779
  decide +kernel

theorem extResult1 : ExtensionFor case1 := by
  refine ext_cert extOK1 extCombined1 ?_ ?_
  · decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine Or.inr ⟨case1.map Step.g, List.get_mem reps ⟨1, by decide⟩, redundant_cons ?_⟩
    exact Or.inl row_zero
  · refine Or.inr ⟨case1.map Step.g, List.get_mem reps ⟨1, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 3) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect1_8
  · refine Or.inr ⟨case2.map Step.g, List.get_mem reps ⟨2, by decide⟩, ?_⟩
    apply verify_orbit (h := perm7 0 1 2 3 4 5 6) (k := perm7 0 1 2 3 4 5 6) <;> decide +kernel
  · exact extDirect1_65
  · exact extDirect1_66
  · exact extDirect1_412
  · exact extDirect1_665
  · exact extDirect1_773
  · exact extDirect1_1024
  · refine Or.inr ⟨case1.map Step.g, List.get_mem reps ⟨1, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1297) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect1_1302
  · refine Or.inr ⟨case1.map Step.g, List.get_mem reps ⟨1, by decide⟩, redundant_cons ?_⟩
    refine Or.inr ⟨?_, inSigned_correct.mp ?_⟩
    · exact fun h => (show sameP (row 1356) e ≠ true by decide +kernel) (sameP_eq.mpr h)
    · decide +kernel
  · exact extDirect1_1359
  · exact extDirect1_1669
  · exact extDirect1_1674
  · exact extDirect1_1776
  · exact extDirect1_1779

end A7
