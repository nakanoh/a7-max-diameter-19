module

public import A7.Witnesses
public import A7.Reduction

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


def reps : List (List P) := [
  [p0124365, p1230546],
  [p0124365, p3450216],
  [p0124365, p0213546, p3450216],
  [p0124365, p0351426, p1043256],
  [p0124365, p1345620],
  [p0124365, p0132546, p3420156],
  [p0124365, p0132546, p3520416],
  [p0124365, p0215643, p1032456],
  [p0124365, p1235064],
  [p0124365, p1235406],
  [p0124365, p1352406]]

theorem reps_upper : ∀ l ∈ reps, DiamLE (pick l) 19 := by
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact diam_mono witness0.1.1 (by decide) witness0.2.1
  · exact diam_mono witness1.1.1 (by decide) witness1.2.1
  · exact diam_mono witness2.1.1 (by decide) witness2.2.1
  · exact diam_mono witness3.1.1 (by decide) witness3.2.1
  · exact diam_mono witness4.1.1 (by decide) witness4.2.1
  · exact diam_mono witness5.1.1 (by decide) witness5.2.1
  · exact diam_mono witness6.1.1 (by decide) witness6.2.1
  · exact diam_mono witness7.1.1 (by decide) witness7.2.1
  · exact diam_mono witness8.1.1 (by decide) witness8.2.1
  · exact diam_mono witness9.1.1 (by decide) witness9.2.1
  · exact diam_mono witness10.1.1 (by decide) witness10.2.1

theorem reps_exact : ∀ r ∈ reps, ∃ d, 17 ≤ d ∧ d ≤ 19 ∧ Exact (pick r) d := by
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨19, by decide, by decide, witness0⟩
  · exact ⟨19, by decide, by decide, witness1⟩
  · exact ⟨18, by decide, by decide, witness2⟩
  · exact ⟨18, by decide, by decide, witness3⟩
  · exact ⟨18, by decide, by decide, witness4⟩
  · exact ⟨17, by decide, by decide, witness5⟩
  · exact ⟨17, by decide, by decide, witness6⟩
  · exact ⟨17, by decide, by decide, witness7⟩
  · exact ⟨17, by decide, by decide, witness8⟩
  · exact ⟨17, by decide, by decide, witness9⟩
  · exact ⟨17, by decide, by decide, witness10⟩

theorem diameter_at_least_19 : ∃ S, Exact S 19 := ⟨_, witness0⟩

theorem all_rows_even {i : Nat} (hi : i < 2520) : Even (row i) := by
  have h : ∀ s ∈ case0, s.OK := by
    simp only [case0, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok1230546
  apply even_ball (chosen_valid h) (d := 19)
  apply (search_bit h 19 hi).mp
  rw [show search case0 19 = width by decide +kernel]
  exact width_bit hi

end A7
