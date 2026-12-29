module

public import Std

/-! A network acts on a bitset by parallel transpositions. The route of a bit
is read backwards, so a membership test on the output reduces to a membership
test on the input. -/

@[expose] public section

namespace A7

/-- Each pair consists of a distance and a mask of lower endpoints. -/
abbrev Net := List (Nat × Nat)

def stage (d m x : Nat) : Nat :=
  let z := (x ^^^ (x >>> d)) &&& m
  (x ^^^ z) ^^^ (z <<< d)

def sourceBit (d m i : Nat) : Nat :=
  if m.testBit i then d + i else if (m <<< d).testBit i then i - d else i

def run : Net → Nat → Nat
  | [], x => x
  | (d, m) :: rest, x => run rest (stage d m x)

def route : Net → Nat → Nat
  | [], i => i
  | (d, m) :: rest, i => sourceBit d m (route rest i)

def good : Net → Bool
  | [] => true
  | (d, m) :: rest => ((m &&& (m <<< d)) == 0) && good rest

private theorem upper_bit (d m x i : Nat) :
    (((x ^^^ (x >>> d)) &&& m) <<< d).testBit i =
      ((x.testBit (i - d) ^^ x.testBit i) && (m <<< d).testBit i) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft]
  by_cases hi : i ≥ d
  · simp [hi, Nat.add_sub_of_le hi]
  · simp [hi]

theorem stage_bit {d m : Nat} (h : m &&& (m <<< d) = 0) (x i : Nat) :
    (stage d m x).testBit i = x.testBit (sourceBit d m i) := by
  have disjoint := congrArg (fun a : Nat => a.testBit i) h
  change (m &&& (m <<< d)).testBit i = (0 : Nat).testBit i at disjoint
  rw [Nat.testBit_and, Nat.zero_testBit] at disjoint
  unfold stage sourceBit
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_xor, upper_bit, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight]
  cases hl : m.testBit i <;> cases hu : (m <<< d).testBit i <;>
    simp [hl, hu] at disjoint ⊢
  rw [Bool.xor_left_comm]
  simp

theorem run_bit {n : Net} (h : good n = true) (x i : Nat) :
    (run n x).testBit i = x.testBit (route n i) := by
  induction n generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨d, m⟩ := p
    simp only [good, Bool.and_eq_true, beq_iff_eq] at h
    rw [run, route, ih h.2, stage_bit h.1]

end A7
