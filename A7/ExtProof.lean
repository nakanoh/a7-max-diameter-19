module

public import A7.ExtCore

/-!
The propagation invariant accepts an arbitrary word for the prospective
extra generator. Each round consumes at most one further step. The final
test uses the one-step word consisting of the extra generator itself.
-/

@[expose] public section

namespace A7

variable {S : P → Prop} {l : List Step} {i j d k t : Nat} {bad : List Nat}

theorem both_sound {b : Nat} (h : (bothDirections b).testBit j = true)
    (hj : j < 2520) (hv : Valid S) (hb : Ball S k (row j)) :
    ∃ u, u < 2520 ∧ b.testBit u = true ∧ Ball S k (row u) := by
  rw [bothDirections, Nat.testBit_or, Bool.or_eq_true, run_bit invGood] at h
  rcases h with h | h
  · exact ⟨_, hj, h, hb⟩
  · exact ⟨_, invBound hj, h, ball_inverse hv hb (invMove hj)⟩

theorem add_step {a b : P} {n : Net} (hb : Ball S k (row j))
    (hb' : Signed S b) (hab : mul a b = e) (hn : Checked a n) :
    Ball S (k+1) (row (route n j)) := by
  refine Or.inr ⟨b, hb', ?_⟩
  rw [hn.move, mul_assoc, hab]
  exact hb

theorem spread_sound (hl : ∀ s ∈ l, s.OK)
    (hv : Valid S) (sub : ∀ a, chosen l a → S a)
    (h : (spread l t d).testBit j = true) (hj : j < 2520)
    (hb : Ball S k (row j)) : Ball S (k+d) (row t) := by
  induction d generalizing j k with
  | zero =>
    rw [spread] at h
    obtain ⟨u, _, h', hball⟩ := both_sound h hj hv hb
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h'
    exact h' ▸ hball
  | succ d ih =>
    rw [spread] at h
    obtain ⟨u, hu, h', hball⟩ := both_sound h hj hv hb
    rw [Nat.testBit_or, Bool.or_eq_true, expand_bit] at h'
    rcases h' with h' | ⟨s, hs, hf | hr⟩
    · exact Or.inl (ih h' hu hball)
    · obtain ⟨_, hgr, hrg, hnet, _⟩ := hl s hs
      have hs' : S s.g := sub _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      have hs'' : Signed S s.r := Or.inr ⟨s.g, hs', hrg, hgr⟩
      rw [run_bit hnet.1] at hf
      rw [show k + (d + 1) = k + 1 + d by omega]
      exact ih hf (hnet.bound hu) (add_step hball hs'' hgr hnet)
    · obtain ⟨_, _, hrg, _, hnet⟩ := hl s hs
      have hs' : S s.g := sub _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [run_bit hnet.1] at hr
      rw [show k + (d + 1) = k + 1 + d by omega]
      exact ih hr (hnet.bound hu) (add_step hball (Or.inl hs') hrg hnet)

theorem extMaskBit (u : List Nat) : (extMask u).testBit i = true ↔ i ∈ u := by
  induction u with
  | nil => simp [extMask]
  | cons a t ih =>
    rw [extMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, eq_comm (a := a) (b := i)]

theorem batch_append {a b : List Nat} (ha : batch l bad a = true) (hb : batch l bad b = true) :
    batch l bad (a ++ b) = true := by
  simp only [batch, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha, hb⟩

theorem via_batch {ts : List Nat} (hl : ∀ s ∈ l, s.OK)
    (hv : Valid S) (sub : ∀ a, chosen l a → S a)
    (check : batch l bad ts = true)
    (done : search l 16 ||| bothDirections (extMask ts) = width)
    (hj : j < 2520) (ha : S (row j)) (hn : j ∉ bad) : DiamLE S 16 := by
  have solve {u : Nat} (hu : (extMask ts).testBit u = true) : Ball S 16 (row u) := by
    have h := List.all_eq_true.mp check u ((extMaskBit _).mp hu)
    have eq : spread l u 15 ||| extMask bad = width := eq_of_beq h
    have hbit := width_bit hj
    rw [← eq, Nat.testBit_or, Bool.or_eq_true, extMaskBit] at hbit
    obtain ⟨a, _, hja, haj⟩ := even_inv (hv _ ha)
    have hb : Ball S 1 (row j) := Or.inr ⟨a, Or.inr ⟨_, ha, haj, hja⟩, hja⟩
    exact spread_sound hl hv sub (hbit.resolve_right hn) hj hb
  apply (diam_iff hv _).mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := covers hx
  have h := width_bit hi
  rw [← done, Nat.testBit_or, Bool.or_eq_true, bothDirections, Nat.testBit_or,
    Bool.or_eq_true, run_bit invGood] at h
  rcases h with h | h | h
  · exact ball_subset sub ((search_bit hl _ hi).mp h)
  · exact solve h
  · obtain ⟨a, _, hax, hxa⟩ := even_inv hx
    have eq := inv_unique hxa (invMove hi)
    rw [eq] at hxa
    exact ball_inverse hv (solve h) hxa

end A7
