module

public import A7.Obstruction
public import A7.LowBound

@[expose] public section
namespace A7

def Present (S : P → Prop) (l : List P) : Prop := ∀ a ∈ l, Signed S a
def Ban (l : List P) : Prop := ∀ S, Bad S → Present S l → False

/-- Bits in m are incompatible with the simultaneous presence of l. -/
def Block (l : List P) (m : Nat) : Prop :=
  ∀ S, Bad S → Present S l → ∀ i, i < 2520 → Signed S (row i) → m.testBit i = false

variable {S : P → Prop} {l t : List P} {m n : Nat}

theorem ban_low (h : DiamLE (pick l) 16) : Ban l := by
  intro S B hp
  have hv : Valid (pick l) := fun x hx => signed_even B.gen.1 (hp x hx)
  exact B.not_full hp ⟨hv,fun x hx => ⟨_,(diam_iff hv _).mp h x hx⟩⟩ (.inl h)

theorem ban_high (h : l ∈ reps) : Ban l := by
  intro S B hp
  obtain ⟨_,_,_,he⟩ := reps_exact _ h
  exact B.not_full hp he.1 (.inr ⟨l,h,SameOrbit.refl _⟩)

theorem Block.join (a : Block l m) (b : Block l n) : Block l (m ||| n) := by
  intro S B hp i hi hs
  rw [Nat.testBit_or,a S B hp i hi hs,b S B hp i hi hs]; rfl

theorem Block.cut (a : Block l m) (he : n &&& m = n) : Block l n := by
  intro S B hp i hi hs
  have eq := congrArg (fun x : Nat => x.testBit i) he
  change (n &&& m).testBit i = n.testBit i at eq
  rw [Nat.testBit_and, a S B hp i hi hs, Bool.and_false] at eq
  exact eq.symm

theorem block0 (l : List P) : Block l 0 := fun _ _ _ i _ _ => Nat.zero_testBit i

def Absent (l : List P) (m : Nat) : Prop :=
  ∀ S, Bad S → Present S l → ∃ i, i < 2520 ∧ Signed S (row i) ∧ m.testBit i = true

theorem close (a : Absent l m) (b : Block l n) (he : m &&& n = m) : Ban l := by
  intro S B hp
  obtain ⟨i,hi,hs,h⟩ := a S B hp
  have h' := (b.cut he) S B hp i hi hs
  rw [h] at h'
  contradiction

theorem reach_fixed {ls : List Step} (ok : ∀ s ∈ ls, s.OK) {d : Nat}
    (eq : search ls (d+1) = search ls d) (i : Nat) (hi : i < 2520)
    {k : Nat} (h : Ball (chosen ls) k (row i)) : Ball (chosen ls) d (row i) := by
  have e1 (x : P) (hx : Even x) (hh : Ball (chosen ls) (d+1) x) : Ball (chosen ls) d x := by
    obtain ⟨j,hj,rfl⟩ := covers hx
    rw [← search_bit ok _ hj,eq,search_bit ok _ hj] at hh
    exact hh
  have aux (x : P) (n : Nat) (hh : Ball (chosen ls) n x) : Ball (chosen ls) d x := by
    induction n generalizing x with
    | zero => exact ball_mono (Nat.zero_le _) hh
    | succ n ih =>
      apply e1 x (even_ball (chosen_valid ok) hh)
      rcases hh with hh | ⟨a,ha,hx⟩
      · exact .inl (ih x hh)
      · exact .inr ⟨a,ha,ih _ hx⟩
  exact e1 _ (all_rows_even hi) (.inl (aux _ _ h))

theorem proper_check {ls : List Step} (ok : ∀ s ∈ ls, s.OK) {d j : Nat}
    (eq : search ls (d+1) = search ls d)
    (miss : j < 2520 ∧ (search ls d).testBit j = false)
    (he : search ls d ^^^ search ls 1 = m)
    (hn : search ls d ^^^ width = n) :
    Block (ls.map Step.g) m ∧ Absent (ls.map Step.g) n := by
  have hv := chosen_valid ok
  constructor
  · intro S B hp i hi hs
    rw [← he, Nat.testBit_xor]
    have iff1 : (search ls d).testBit i = true ↔ (search ls 1).testBit i = true := by
      rw [search_bit ok _ hi,search_bit ok _ hi]
      refine ⟨fun h => ?_,reach_fixed ok eq i hi⟩
      obtain ⟨b,_,hab,hba⟩ := even_inv (all_rows_even hi)
      exact .inr ⟨b,signed_flip (B.contains (T := chosen ls) hp hs h) hab hba,hab⟩
    rw [Bool.eq_iff_iff.mpr iff1]
    simp
  · intro S B hp
    apply Classical.byContradiction
    intro no
    have gen : Generates (chosen ls) := by
      apply replace_generators hv B.gen
      intro x hx
      obtain ⟨i,hi,rfl⟩ := covers (B.gen.1 _ hx)
      refine ⟨d,(search_bit ok d hi).mp ?_⟩
      cases hh : (search ls d).testBit i with
      | true => rfl
      | false =>
        apply False.elim
        apply no
        refine ⟨i,hi,.inl hx,?_⟩
        rw [← hn,Nat.testBit_xor,hh,width_bit hi]; rfl
    obtain ⟨_,ha⟩ := gen.2 _ (all_rows_even miss.1)
    have hb := (search_bit ok d miss.1).mpr (reach_fixed ok eq j miss.1 ha)
    rw [miss.2] at hb
    contradiction

end A7
