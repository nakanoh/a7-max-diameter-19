module

public import A7.Rows
public import A7.Graph

/-! The row table is certified by closure under multiplication by 3-cycles. -/

@[expose] public section
namespace A7
set_option exponentiation.threshold 3000

def pick (l : List P) (x : P) := x ∈ l
def width : Nat := 2^2520 - 1

def raw (i : Nat) (p : Pt) : Nat :=
  ((plane0 p).testBit i).toNat + 2 * ((plane1 p).testBit i).toNat +
    4 * ((plane2 p).testBit i).toNat

def row (i : Nat) : P := fun p => ⟨raw i p % 7, Nat.mod_lt _ (by decide)⟩

def Checked (a : P) (n : Net) : Prop :=
  good n = true ∧ run n width = width ∧ ∀ p : Pt, run n (plane0 p) = plane0 (a p) ∧
    run n (plane1 p) = plane1 (a p) ∧ run n (plane2 p) = plane2 (a p)

instance (a : P) (n : Net) : Decidable (Checked a n) := by unfold Checked; infer_instance

theorem Checked.bound {a : P} {n : Net} (h : Checked a n) {i : Nat} (hi : i < 2520) :
    route n i < 2520 := by
  have he := run_bit h.1 width i
  rw [h.2.1] at he
  unfold width at he
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at he
  simpa [hi] using he

theorem Checked.move {a : P} {n : Net} (h : Checked a n) (i : Nat) :
    row (route n i) = mul (row i) a := by
  funext p
  obtain ⟨h0,h1,h2⟩ := h.2.2 p
  apply Fin.ext
  change raw (route n i) p % 7 = raw i (a p) % 7
  unfold raw
  rw [← run_bit h.1, ← run_bit h.1, ← run_bit h.1, h0, h1, h2]

theorem row_zero : row 0 = e := by
  funext i
  exact (show ∀ j, row 0 j = e j by decide +kernel) i

def matchBit (p : Nat) (b : Bool) : Nat := if b then p else width ^^^ p

def matchCol (p : Pt) : Nat :=
  matchBit (plane0 p) (p.val.testBit 0) &&& matchBit (plane1 p) (p.val.testBit 1) &&&
  matchBit (plane2 p) (p.val.testBit 2)

theorem matchBit_true {i x : Nat} {b : Bool} (hi : i < 2520) (h : x.testBit i = b) :
    (matchBit x b).testBit i = true := by
  have ht : width.testBit i = true := by rw [width,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hi
  cases b <;> simp [matchBit, Nat.testBit_xor, h, ht]

theorem matchCol_true {i : Nat} (hi : i < 2520) (he : row i = e) (p : Pt) :
    (matchCol p).testBit i = true := by
  have h : raw i p % 7 = p.val := congrArg Fin.val (congrFun he p)
  have hu : (plane0 p &&& plane1 p &&& plane2 p).testBit i = false := by
    rw [show plane0 p &&& plane1 p &&& plane2 p = 0 from
      (show ∀ j, plane0 j &&& plane1 j &&& plane2 j = 0 by decide +kernel) p]
    exact Nat.zero_testBit _
  rw [Nat.testBit_and, Nat.testBit_and] at hu
  have eqs : (plane0 p).testBit i = p.val.testBit 0 ∧
      (plane1 p).testBit i = p.val.testBit 1 ∧ (plane2 p).testBit i = p.val.testBit 2 := by
    rw [← h]
    unfold raw
    cases h0 : (plane0 p).testBit i <;> cases h1 : (plane1 p).testBit i <;>
      cases h2 : (plane2 p).testBit i <;> first | decide | simp [h0,h1,h2] at hu
  unfold matchCol
  rw [Nat.testBit_and, Nat.testBit_and, matchBit_true hi eqs.1,
    matchBit_true hi eqs.2.1, matchBit_true hi eqs.2.2]
  rfl

theorem row_id {i : Nat} (hi : i < 2520) : (2^0 : Nat).testBit i = true ↔ row i = e := by
  constructor
  · rw [Nat.testBit_two_pow, decide_eq_true_eq]
    rintro rfl
    exact row_zero
  intro he
  have hh : matchCol 0 &&& matchCol 1 &&& matchCol 2 &&& matchCol 3 &&&
      matchCol 4 &&& matchCol 5 &&& matchCol 6 = 2^0 := by decide +kernel
  rw [← hh]
  simp only [Nat.testBit_and, matchCol_true hi he, Bool.and_self]

end A7
