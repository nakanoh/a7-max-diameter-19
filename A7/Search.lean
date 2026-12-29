module

public import A7.Cover

/-! Each set bit certifies a walk of bounded length. -/
@[expose] public section
namespace A7
set_option exponentiation.threshold 3000

structure Step where
  g : P
  r : P
  fwd : Net
  back : Net

def Step.OK (s : Step) : Prop :=
  Even s.g ∧ mul s.g s.r = e ∧ mul s.r s.g = e ∧ Checked s.g s.fwd ∧ Checked s.r s.back

def chosen (l : List Step) : P → Prop := pick (l.map Step.g)

def expand (x : Nat) : List Step → Nat
  | [] => 0
  | s :: ss => run s.fwd x ||| run s.back x ||| expand x ss

def search (l : List Step) : Nat → Nat
  | 0 => 2^0
  | n+1 => let x := search l n; x ||| expand x l

theorem chosen_valid {l : List Step} (h : ∀ s ∈ l, s.OK) : Valid (chosen l) := by
  intro a ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  exact (h s hs).1

theorem inv_unique {x a b : P} (h : mul x a = e) (k : mul a b = e) : x = b := by
  calc
    x = mul x (mul a b) := by rw [k]; rfl
    _ = mul (mul x a) b := rfl
    _ = b := by rw [h]; rfl

theorem signed_chosen {l : List Step} (h : ∀ s ∈ l, s.OK) (a : P) :
    Signed (chosen l) a ↔ ∃ s ∈ l, a = s.g ∨ a = s.r := by
  constructor
  · rintro (ha | ⟨b, hb, hab, _⟩)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact ⟨s, hs, .inl rfl⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      exact ⟨s, hs, .inr (inv_unique hab (h s hs).2.1)⟩
  · rintro ⟨s, hs, hgs⟩
    have m : chosen l s.g := List.mem_map.mpr ⟨s, hs, rfl⟩
    rcases hgs with rfl | rfl
    · exact .inl m
    · exact .inr ⟨_, m, (h s hs).2.2.1, (h s hs).2.1⟩

theorem expand_bit (x i : Nat) (l : List Step) :
    (expand x l).testBit i = true ↔
      ∃ s ∈ l, (run s.fwd x).testBit i = true ∨ (run s.back x).testBit i = true := by
  induction l with
  | nil => simp [expand]
  | cons s l ih =>
    rw [expand, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem search_bit {l : List Step} (h : ∀ s ∈ l, s.OK) (d : Nat)
    {i : Nat} (hi : i < 2520) :
    (search l d).testBit i = true ↔ Ball (chosen l) d (row i) := by
  induction d generalizing i with
  | zero => exact row_id hi
  | succ d ih =>
    rw [search, Nat.testBit_or, Bool.or_eq_true, ih hi, expand_bit, Ball]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨s, hs, he⟩
      obtain ⟨_, _, _, hf, hb⟩ := h s hs
      rw [run_bit hf.1, run_bit hb.1, ih (hf.bound hi), ih (hb.bound hi),
        hf.move, hb.move] at he
      rcases he with he | he
      · exact ⟨_, (signed_chosen h _).mpr ⟨s, hs, .inl rfl⟩, he⟩
      · exact ⟨_, (signed_chosen h _).mpr ⟨s, hs, .inr rfl⟩, he⟩
    · rintro ⟨a, ha, he⟩
      obtain ⟨s, hs, hg⟩ := (signed_chosen h _).mp ha
      obtain ⟨_, _, _, hf, hb⟩ := h s hs
      refine ⟨s, hs, ?_⟩
      rw [run_bit hf.1, run_bit hb.1, ih (hf.bound hi), ih (hb.bound hi), hf.move, hb.move]
      rcases hg with rfl | rfl
      · exact .inl he
      · exact .inr he

theorem even_ball {S : P → Prop} (hv : Valid S) {x : P} {d : Nat}
    (h : Ball S d x) : Even x := by
  induction d generalizing x with
  | zero =>
    change x = e at h
    exact h.symm ▸ Even.id
  | succ d ih =>
    rcases h with h | ⟨a, ha, hx⟩
    · exact ih h
    obtain ⟨b, hb, hab, _⟩ := even_inv (signed_even hv ha)
    have t : Even (mul x (mul a b)) := even_mul (x := mul x a) (ih hx) hb
    rw [hab] at t
    exact t

theorem width_bit {i : Nat} (hi : i < 2520) : width.testBit i = true := by
  rw [width, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

theorem certify {l : List Step} (h : ∀ s ∈ l, s.OK) {d i : Nat}
    (done : search l d = width) (hi : i < 2520)
    (miss : (search l (d-1)).testBit i = false) : Exact (chosen l) d := by
  have hit (j : Nat) (hj : j < 2520) : Ball (chosen l) d (row j) :=
    (search_bit h d hj).mp (by rw [done]; exact width_bit hj)
  apply exact_of_ball (chosen_valid h)
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := covers hx
    exact hit j hj
  · refine ⟨_, even_ball (chosen_valid h) (hit i hi), ?_⟩
    rw [← search_bit h _ hi, miss]
    decide

end A7
