module

public import A7.Search

/-! An upper bound only needs the final ball and a bound on the number of
steps. The candidate supports and the case-specific bounds are untrusted. -/

@[expose] public section

namespace A7

theorem lowNil : ∀ s ∈ ([] : List Step), s.OK := by simp

theorem lowCons {s : Step} {l : List Step} (hs : s.OK) (hl : ∀ t ∈ l, t.OK) :
    ∀ t ∈ s :: l, t.OK := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hs
  · exact hl t ht

theorem lowBound {l : List Step} {d : Nat} (h : ∀ s ∈ l, s.OK)
    (hd : d ≤ 16) (done : search l d = width) : DiamLE (chosen l) 16 := by
  apply (diam_iff (chosen_valid h) _).mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := covers hx
  apply ball_mono hd
  exact (search_bit h d hi).mp (by rw [done]; exact width_bit hi)

end A7
