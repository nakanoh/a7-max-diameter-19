module

public import Init

/-!
The alternating group on seven letters, realized as the subgroup generated
by the three-cycles. Products act on points from right to left.
-/

@[expose] public section

namespace A7

abbrev Pt := Fin 7
abbrev P := Pt → Pt

def mul (x y : P) : P := fun i => x (y i)
def e : P := fun i => i

def swap (a b : Pt) : P :=
  fun i => if i = a then b else if i = b then a else i

def turn (a b c : Pt) : P := mul (swap a b) (swap b c)

inductive Even : P → Prop where
  | id : Even e
  | step {x : P} (hx : Even x) (a b c : Pt)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Even (mul x (turn a b c))

theorem mul_assoc (x y z : P) : mul (mul x y) z = mul x (mul y z) := rfl

theorem even_turn {a b c : Pt} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Even (turn a b c) :=
  Even.step Even.id a b c hab hbc hac

theorem even_mul {x y : P} (hx : Even x) (hy : Even y) : Even (mul x y) := by
  induction hy with
  | id => exact hx
  | step _ a b c hab hbc hac ih => exact Even.step ih a b c hab hbc hac

private theorem swap_cancel (a b i : Pt) : swap a b (swap b a i) = i := by
  by_cases h : a = b
  · subst b
    by_cases ha : i = a <;> simp [swap, ha]
  by_cases hb : i = b
  · subst i
    simp [swap]
  by_cases ha : i = a
  · subst i
    simp [swap, h, Ne.symm h]
  simp [swap, ha, hb]

theorem turn_cancel (a b c i : Pt) : turn a b c (turn c b a i) = i := by
  unfold turn mul
  rw [swap_cancel, swap_cancel]

theorem even_inv {x : P} (hx : Even x) :
    ∃ y : P, Even y ∧ mul x y = e ∧ mul y x = e := by
  induction hx with
  | id => exact ⟨e, Even.id, rfl, rfl⟩
  | @step u _ a b c hab hbc hac ih =>
    obtain ⟨y, hy, uy, yu⟩ := ih
    refine ⟨mul (turn c b a) y, even_mul (even_turn hbc.symm hab.symm hac.symm) hy, ?_, ?_⟩
    · funext i
      change u (turn a b c (turn c b a (y i))) = i
      rw [turn_cancel]
      exact congrFun uy i
    · funext i
      have h : y (u (turn a b c i)) = turn a b c i := congrFun yu _
      change turn c b a (y (u (turn a b c i))) = i
      rw [h, turn_cancel]

theorem inv_injective {h k : P} (kh : mul k h = e) : Function.Injective h := by
  intro a b hab
  have ha : k (h a) = a := congrFun kh a
  have hb : k (h b) = b := congrFun kh b
  exact ha.symm.trans ((congrArg k hab).trans hb)

def Conj (h k x : P) := mul (mul h x) k

theorem conj_mul {h k : P} (kh : mul k h = e) (x y : P) :
    Conj h k (mul x y) = mul (Conj h k x) (Conj h k y) := by
  funext i
  have hk : k (h (y (k i))) = y (k i) := congrFun kh _
  change h (x (y (k i))) = h (x (k (h (y (k i)))))
  rw [hk]

private theorem conj_swap {h k : P} (hk : mul h k = e) (kh : mul k h = e) (a b : Pt) :
    Conj h k (swap a b) = swap (h a) (h b) := by
  funext i
  have hi : h (k i) = i := congrFun hk i
  have test (p : Pt) : k i = p ↔ i = h p :=
    ⟨fun hp => hi.symm.trans (congrArg h hp),
     fun hp => inv_injective kh (hi.trans hp)⟩
  change h (swap a b (k i)) = swap (h a) (h b) i
  simp only [swap, test, apply_ite h, hi]

theorem conj_turn {h k : P} (hk : mul h k = e) (kh : mul k h = e) (a b c : Pt) :
    Conj h k (turn a b c) = turn (h a) (h b) (h c) := by
  unfold turn
  rw [conj_mul kh, conj_swap hk kh, conj_swap hk kh]

theorem even_conj {h k x : P} (hk : mul h k = e) (kh : mul k h = e) (hx : Even x) :
    Even (Conj h k x) := by
  induction hx with
  | id =>
    change Even (mul h k)
    rw [hk]
    exact Even.id
  | step _ a b c hab hbc hac ih =>
    rw [conj_mul kh, conj_turn hk kh]
    exact Even.step ih _ _ _ (fun H => hab (inv_injective kh H))
      (fun H => hbc (inv_injective kh H)) (fun H => hac (inv_injective kh H))

def word3 : List (Pt × Pt × Pt) → P
  | [] => e
  | (a, b, c) :: rest => mul (turn a b c) (word3 rest)

theorem even_word3 (w : List (Pt × Pt × Pt))
    (hw : w.all (fun t => t.1 != t.2.1 && t.2.1 != t.2.2 && t.1 != t.2.2) = true) :
    Even (word3 w) := by
  induction w with
  | nil => exact Even.id
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hw
    obtain ⟨⟨⟨hab, hbc⟩, hac⟩, ht⟩ := hw
    exact even_mul (even_turn hab hbc hac) (ih ht)

end A7
