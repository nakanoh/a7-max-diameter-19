module

public import A7.Group

/-!
The unrestricted generating set is a predicate on functions on seven points.
Validity requires each selected function to be an even permutation. The graph
forgets orientations and deletes loops. Balls use right multiplication by a
generator or its inverse, allowing the current vertex to remain in the ball.
-/

@[expose] public section

namespace A7

def Signed (S : P → Prop) (a : P) : Prop :=
  S a ∨ ∃ b, S b ∧ mul a b = e ∧ mul b a = e

def Ball (S : P → Prop) : Nat → P → Prop
  | 0, x => x = e
  | n+1, x => Ball S n x ∨ ∃ a, Signed S a ∧ Ball S n (mul x a)

def Valid (S : P → Prop) := ∀ x, S x → Even x

def Generates (S : P → Prop) := Valid S ∧ ∀ x, Even x → ∃ n, Ball S n x

/-- Symmetrization of the relation given by a single right multiplication. -/
def Adj (S : P → Prop) (x y : P) : Prop :=
  Even x ∧ Even y ∧ x ≠ y ∧
    ((∃ a, S a ∧ mul x a = y) ∨ ∃ a, S a ∧ mul y a = x)

/-- A walk of length at most the given bound, with both vertices in A₇. -/
def Walk (S : P → Prop) : Nat → P → P → Prop
  | 0, x, y => Even x ∧ x = y
  | n+1, x, y => Walk S n x y ∨ ∃ z, Walk S n x z ∧ Adj S z y

def DiamLE (S : P → Prop) (n : Nat) :=
  ∀ x y, Even x → Even y → Walk S n x y

def Exact (S : P → Prop) (d : Nat) :=
  Generates S ∧ DiamLE S d ∧ ¬ DiamLE S (d-1)

variable {S T : P → Prop} {x y a : P} {m n : Nat}

theorem adj_symm (h : Adj S x y) : Adj S y x :=
  ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.symm⟩

theorem adj_irrefl (S : P → Prop) (x : P) : ¬ Adj S x x :=
  fun h => h.2.2.1 rfl

theorem signed_even (hv : Valid S) (ha : Signed S a) : Even a := by
  rcases ha with h | ⟨b, hb, hab, _⟩
  · exact hv a h
  obtain ⟨c, hc, hbc, _⟩ := even_inv (hv b hb)
  have eq : a = c := calc
    a = mul a (mul b c) := by rw [hbc]; rfl
    _ = mul (mul a b) c := rfl
    _ = c := by rw [hab]; rfl
  exact eq.symm ▸ hc

theorem ball_mono (hmn : m ≤ n) (h : Ball S m x) : Ball S n x := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem signed_subset (hst : ∀ a, S a → T a) (h : Signed S x) : Signed T x := by
  rcases h with hs | ⟨b, hb, hy, hz⟩
  · exact Or.inl (hst x hs)
  · exact Or.inr ⟨b, hst b hb, hy, hz⟩

theorem ball_signed_subset (hst : ∀ a, Signed S a → Signed T a)
    (h : Ball S n x) : Ball T n x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rcases h with h | ⟨a, ha, hy⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨a, hst a ha, ih hy⟩

theorem ball_subset (hst : ∀ a, S a → T a) (h : Ball S n x) : Ball T n x :=
  ball_signed_subset (fun _ => signed_subset hst) h

theorem ball_of_walk (hv : Valid S) (h : Walk S n e x) : Ball S n x := by
  induction n generalizing x with
  | zero => exact h.2.symm
  | succ n ih =>
    rcases h with h | ⟨z, hz, _, _, _, hzx | hxz⟩
    · exact Or.inl (ih h)
    · obtain ⟨a, ha, rfl⟩ := hzx
      obtain ⟨b, _, hab, hba⟩ := even_inv (hv a ha)
      refine Or.inr ⟨b, Or.inr ⟨a, ha, hba, hab⟩, ?_⟩
      change Ball S n (mul z (mul a b))
      rw [hab]
      exact ih hz
    · obtain ⟨a, ha, rfl⟩ := hxz
      exact Or.inr ⟨a, Or.inl ha, ih hz⟩

theorem walk_of_ball (hv : Valid S) (hx : Even x) (hy : Even y)
    (h : Ball S n y) : Walk S n x (mul x y) := by
  induction n generalizing y with
  | zero =>
    change y = e at h
    subst y
    exact ⟨hx, rfl⟩
  | succ n ih =>
    rcases h with h | ⟨a, ha, hya⟩
    · exact Or.inl (ih hy h)
    have hEven := even_mul hy (signed_even hv ha)
    have w := ih hEven hya
    by_cases hloop : mul x (mul y a) = mul x y
    · rw [hloop] at w
      exact Or.inl w
    refine Or.inr ⟨_, w, even_mul hx hEven, even_mul hx hy, hloop, ?_⟩
    rcases ha with ha | ⟨b, hb, hab, _⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · refine Or.inl ⟨b, hb, ?_⟩
      change mul (mul x y) (mul a b) = _
      rw [hab]
      rfl

theorem diam_iff (hv : Valid S) (n : Nat) :
    DiamLE S n ↔ ∀ x, Even x → Ball S n x := by
  constructor
  · intro h x hx
    exact ball_of_walk hv (h e x Even.id hx)
  · intro h x y hx hy
    obtain ⟨a, ha, hxa, _⟩ := even_inv hx
    have w := walk_of_ball hv hx (even_mul ha hy) (h _ (even_mul ha hy))
    change Walk S n x (mul (mul x a) y) at w
    rw [hxa] at w
    exact w

theorem exact_of_ball {d : Nat} (hv : Valid S) (upper : ∀ x, Even x → Ball S d x)
    (lower : ∃ x, Even x ∧ ¬ Ball S (d-1) x) : Exact S d := by
  refine ⟨⟨hv, fun x hx => ⟨d, upper x hx⟩⟩, (diam_iff hv d).mpr upper, ?_⟩
  obtain ⟨x, hx, h⟩ := lower
  exact fun hd => h ((diam_iff hv _).mp hd x hx)

/-- The nonidentity letters of the symmetrized set, including both orientations. -/
def Support (S : P → Prop) (a : P) : Prop := a ≠ e ∧ Signed S a

/-- Simultaneous conjugation by a permutation of all seven points. -/
def SameOrbit (S T : P → Prop) : Prop :=
  ∃ h k, mul h k = e ∧ mul k h = e ∧ ∀ a, Support S a ↔ Support T (Conj h k a)

variable {h k : P}

theorem conj_cancel (kh : mul k h = e) (x : P) : Conj k h (Conj h k x) = x := by
  change mul (mul (mul k h) x) (mul k h) = x
  rw [kh]
  rfl

theorem SameOrbit.refl (S : P → Prop) : SameOrbit S S :=
  ⟨e, e, rfl, rfl, fun _ => Iff.rfl⟩

theorem SameOrbit.symm (horb : SameOrbit S T) : SameOrbit T S := by
  obtain ⟨h, k, hk, kh, hp⟩ := horb
  refine ⟨k, h, kh, hk, fun a => ?_⟩
  rw [hp, conj_cancel hk]

theorem SameOrbit.trans {U : P → Prop} (hst : SameOrbit S T) (htu : SameOrbit T U) :
    SameOrbit S U := by
  obtain ⟨h, k, hk, kh, hp⟩ := hst
  obtain ⟨f, g, fg, gf, hq⟩ := htu
  refine ⟨mul f h, mul k g, ?_, ?_, fun a => (hp a).trans (hq _)⟩
  · change mul (mul f (mul h k)) g = e
    rw [hk]
    exact fg
  · change mul (mul k (mul g f)) h = e
    rw [gf]
    exact kh

theorem ball_conj (hk : mul h k = e) (kh : mul k h = e)
    (hp : ∀ a, Support S a → Support T (Conj h k a))
    (b : Ball S n x) : Ball T n (Conj h k x) := by
  induction n generalizing x with
  | zero =>
    change x = e at b
    subst x
    exact hk
  | succ n ih =>
    rcases b with b | ⟨a, ha, b⟩
    · exact Or.inl (ih b)
    by_cases he : a = e
    · subst a
      exact Or.inl (ih b)
    refine Or.inr ⟨_, (hp a ⟨he, ha⟩).2, ?_⟩
    rw [← conj_mul kh]
    exact ih b

theorem valid_orbit (horb : SameOrbit S T) (hv : Valid S) : Valid T := by
  obtain ⟨h, k, hk, kh, hp⟩ := horb.symm
  intro a ha
  by_cases he : a = e
  · subst a
    exact Even.id
  have hc := signed_even hv ((hp a).mp ⟨he, Or.inl ha⟩).2
  have hv' := even_conj kh hk hc
  rw [conj_cancel kh] at hv'
  exact hv'

theorem full_orbit (horb : SameOrbit S T) (b : ∀ x, Even x → Ball S n x) :
    ∀ x, Even x → Ball T n x := by
  obtain ⟨h, k, hk, kh, hp⟩ := horb
  intro x hx
  have w := ball_conj hk kh (fun a => (hp a).mp) (b _ (even_conj kh hk hx))
  rw [conj_cancel hk] at w
  exact w

theorem exact_orbit (horb : SameOrbit S T) : Exact S n ↔ Exact T n := by
  suffices transfer : ∀ {U V : P → Prop}, SameOrbit U V → Exact U n → Exact V n from
    ⟨transfer horb, transfer horb.symm⟩
  intro U V ho he
  have hv := valid_orbit ho he.1.1
  have up := full_orbit ho ((diam_iff he.1.1 n).mp he.2.1)
  refine ⟨⟨hv, fun x hx => ⟨n, up x hx⟩⟩, (diam_iff hv n).mpr up, fun hl => he.2.2 ?_⟩
  exact (diam_iff he.1.1 _).mpr (full_orbit ho.symm ((diam_iff hv _).mp hl))

theorem generates_orbit (horb : SameOrbit S T) (hg : Generates S) : Generates T := by
  refine ⟨valid_orbit horb hg.1, ?_⟩
  obtain ⟨h, k, hk, kh, hp⟩ := horb
  intro x hx
  obtain ⟨r, hb⟩ := hg.2 _ (even_conj kh hk hx)
  have w := ball_conj hk kh (fun a => (hp a).mp) hb
  rw [conj_cancel hk] at w
  exact ⟨r, w⟩

theorem ball_support_subset (hst : ∀ a, Support S a → Support T a)
    (hb : Ball S n x) : Ball T n x :=
  ball_conj (h := e) (k := e) rfl rfl hst hb

theorem diam_support_subset (hs : Valid S) (ht : Valid T)
    (hst : ∀ a, Support S a → Support T a) (hd : DiamLE S n) : DiamLE T n :=
  (diam_iff ht n).mpr fun x hx => ball_support_subset hst ((diam_iff hs n).mp hd x hx)

theorem diam_mono (hv : Valid S) (hmn : m ≤ n) (hd : DiamLE S m) : DiamLE S n :=
  (diam_iff hv n).mpr fun x hx => ball_mono hmn ((diam_iff hv m).mp hd x hx)

theorem exact_unique (hm : Exact S m) (hn : Exact S n) : m = n := by
  have h₁ : ¬ m ≤ n - 1 := fun h => hn.2.2 (diam_mono hm.1.1 h hm.2.1)
  have h₂ : ¬ n ≤ m - 1 := fun h => hm.2.2 (diam_mono hn.1.1 h hn.2.1)
  omega

end A7
