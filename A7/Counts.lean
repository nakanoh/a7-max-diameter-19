module

public import A7.Catalog

/-!
Finite counting for the listed representatives. Cardinalities are witnessed
by duplicate-free lists with a proof that membership is exact.
-/

@[expose] public section

namespace A7.Count

set_option maxHeartbeats 2000000

def Size {α : Type} (X : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ X x

section
variable {α β : Type} {S T : α → Prop} {n m : Nat}

theorem Size.congr (h : Size S n) (hST : ∀ x, S x ↔ T x) : Size T n :=
  (show S = T from funext (fun x => propext (hST x))) ▸ h

theorem Size.unique (h : Size S n) (g : Size S m) : n = m := by
  obtain ⟨l, hl, rfl, hs⟩ := h
  obtain ⟨r, hr, rfl, ht⟩ := g
  exact Nat.le_antisymm
    (hl.length_le_of_subset (fun {x} hx => (ht x).mpr ((hs x).mp hx)))
    (hr.length_le_of_subset (fun {x} hx => (hs x).mpr ((ht x).mp hx)))

theorem Size.union (h : Size S n) (g : Size T m) (hd : ∀ x, S x → T x → False) :
    Size (fun x => S x ∨ T x) (n + m) := by
  obtain ⟨l, hl, rfl, hs⟩ := h
  obtain ⟨r, hr, rfl, ht⟩ := g
  refine ⟨l ++ r, List.nodup_append.mpr ⟨hl, hr, ?_⟩, List.length_append, ?_⟩
  · rintro a ha _ hb rfl
    exact hd a ((hs a).mp ha) ((ht a).mp hb)
  · intro x
    rw [List.mem_append, hs, ht]

theorem Size.one (x : α) : Size (fun y => y = x) 1 :=
  ⟨[x], by simp, rfl, fun _ => List.mem_singleton⟩

theorem Size.map (h : Size S n) (f : α → β)
    (hi : ∀ x, S x → ∀ y, S y → f x = f y → x = y) :
    Size (fun z => ∃ x, S x ∧ f x = z) n := by
  obtain ⟨l, hl, rfl, hs⟩ := h
  refine ⟨l.map f, List.pairwise_map.mpr ?_, List.length_map f, ?_⟩
  · exact List.Pairwise.imp_of_mem
      (fun {x y} hx hy ne eq => ne (hi x ((hs x).mp hx) y ((hs y).mp hy) eq)) hl
  · intro z
    simp only [List.mem_map, hs]

theorem Size.fibers (h : Size S n) (F : α → β → Prop)
    (hd : ∀ x, S x → ∀ y, S y → ∀ z, F x z → F y z → x = y)
    (hf : ∀ x, S x → Size (F x) m) :
    Size (fun z => ∃ x, S x ∧ F x z) (n * m) := by
  obtain ⟨l, hl, rfl, hs⟩ := h
  have eq : S = fun x => x ∈ l := funext (fun x => propext (hs x).symm)
  subst S
  clear hs
  induction l with
  | nil => exact ⟨[], List.nodup_nil, (Nat.zero_mul m).symm, by simp⟩
  | cons x xs ih =>
    obtain ⟨notin, hxs⟩ := List.nodup_cons.mp hl
    have tail := ih hxs
      (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    have all := tail.union (hf x (List.mem_cons_self ..)) (by
      rintro z ⟨a, ha, haz⟩ hxz
      have eq := hd a (List.mem_cons_of_mem _ ha) x (List.mem_cons_self ..) z haz hxz
      exact notin (eq ▸ ha))
    rw [List.length_cons, Nat.succ_mul]
    apply all.congr
    intro z
    simp only [List.mem_cons]
    constructor
    · rintro (⟨a, ha, he⟩ | hz)
      · exact ⟨a, Or.inr ha, he⟩
      · exact ⟨x, Or.inl rfl, hz⟩
    · rintro ⟨a, rfl | ha, he⟩
      · exact Or.inr he
      · exact Or.inl ⟨a, ha, he⟩

private theorem uniqList (l : List α) : ∃ n, Size (fun x => x ∈ l) n := by
  induction l with
  | nil => exact ⟨0, [], List.nodup_nil, rfl, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨n, h⟩ := ih
    by_cases hx : x ∈ xs
    · refine ⟨n, h.congr ?_⟩
      intro y
      rw [List.mem_cons]
      exact ⟨Or.inr, fun hy => hy.elim (fun eq => eq.symm ▸ hx) id⟩
    · refine ⟨1+n, ((Size.one x).union h (by rintro _ rfl; exact hx)).congr ?_⟩
      exact fun _ => List.mem_cons.symm

theorem Size.image (h : Size S n) (f : α → β) (hm : 0 < m)
    (hf : ∀ x, S x → Size (fun y => S y ∧ f y = f x) m) :
    Size (fun z => ∃ x, S x ∧ f x = z) (n / m) := by
  obtain ⟨l, hl, hn, hs⟩ := h
  obtain ⟨k, hk⟩ := uniqList (l.map f)
  have image : Size (fun z => ∃ x, S x ∧ f x = z) k := by
    apply hk.congr
    intro z
    simp only [List.mem_map, hs]
  have all := image.fibers (m := m) (fun z x => S x ∧ f x = z)
    (fun _ _ _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hf x hx)
  have ht : Size S (k * m) := all.congr (fun x =>
    ⟨fun ⟨_, _, hsx, _⟩ => hsx, fun hx => ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩)
  rw [show n = k * m from Size.unique ⟨l, hl, hn, hs⟩ ht,
    Nat.mul_div_cancel _ hm]
  exact image

end

/-- All bijections on the letters, including odd permutations. -/
def Perm (p : P) : Prop := ∃ q : P, mul p q = e ∧ mul q p = e

theorem perm_id : Perm e := ⟨e, rfl, rfl⟩

theorem perm_mul {p q : P} (hp : Perm p) (hq : Perm q) : Perm (mul p q) := by
  obtain ⟨u, hpu, hup⟩ := hp
  obtain ⟨v, hqv, hvq⟩ := hq
  refine ⟨mul v u, ?_, ?_⟩
  · change mul p (mul (mul q v) u) = e
    rw [hqv]
    exact hpu
  · change mul v (mul (mul u p) q) = e
    rw [hup]
    exact hvq

def arrangements (xs l : List Pt) : Prop := l.Nodup ∧ l.length = xs.length ∧ l ⊆ xs

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

private theorem arrange_size (n : Nat) (xs : List Pt) (hlen : xs.length = n)
    (hd : xs.Nodup) : Size (arrangements xs) (fac n) := by
  induction n generalizing xs with
  | zero =>
    apply (Size.one ([] : List Pt)).congr
    intro l
    cases l <;> simp [arrangements, hlen]
  | succ n ih =>
    have src : Size (fun x => x ∈ xs) (n+1) := ⟨xs, hd, hlen, fun _ => Iff.rfl⟩
    let F := fun (x : Pt) (l : List Pt) => ∃ r, arrangements (xs.erase x) r ∧ x :: r = l
    have count := src.fibers (m := fac n) F (by
      rintro x _ y _ _ ⟨l, _, rfl⟩ ⟨r, _, eq⟩
      exact (List.cons.inj eq).1.symm) (by
        intro x hx
        have he : (xs.erase x).length = n := by simp [List.length_erase_of_mem hx, hlen]
        exact (ih _ he (hd.erase x)).map (List.cons x)
          (fun _ _ _ _ eq => (List.cons.inj eq).2))
    apply count.congr
    intro l
    constructor
    · rintro ⟨x, hx, r, ⟨hr, hl, hs⟩, rfl⟩
      refine ⟨List.nodup_cons.mpr ⟨fun h => ((hd.mem_erase_iff.mp (hs h)).1 rfl), hr⟩, ?_, ?_⟩
      · simp [hl, List.length_erase_of_mem hx, hlen]
      · intro p hp
        rcases List.mem_cons.mp hp with eq | h
        · exact eq.symm ▸ hx
        · exact (hd.mem_erase_iff.mp (hs h)).2
    · rintro ⟨hr, hl, hs⟩
      cases l with
      | nil => simp [hlen] at hl
      | cons x r =>
        have hx := hs (List.mem_cons_self ..)
        obtain ⟨hxr, hr⟩ := List.nodup_cons.mp hr
        refine ⟨x, hx, r, ⟨hr, ?_, ?_⟩, rfl⟩
        · rw [List.length_erase_of_mem hx, ← hl, List.length_cons]; simp
        · intro p hp
          exact hd.mem_erase_iff.mpr ⟨by rintro rfl; exact hxr hp,
            hs (List.mem_cons_of_mem _ hp)⟩

private def toFun (l : List Pt) : P := fun i => l[i.val]!

private theorem restore (l : List Pt) (hl : l.length = 7) : List.ofFn (toFun l) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hl.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact getElem!_pos l i hj

private theorem inject_of_arr {l : List Pt} (hl : arrangements (List.finRange 7) l) :
    Function.Injective (toFun l) := by
  intro i j heq
  have hn : l.length = 7 := hl.2.1.trans List.length_finRange
  have hi : i.val < l.length := hn.symm ▸ i.isLt
  have hj : j.val < l.length := hn.symm ▸ j.isLt
  unfold toFun at heq
  rw [getElem!_pos l _ hi, getElem!_pos l _ hj] at heq
  have pair := List.pairwise_iff_getElem.mp hl.1
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact False.elim (pair _ _ hi hj h heq)
  · exact Fin.ext h
  · exact False.elim (pair _ _ hj hi h heq.symm)

private theorem arr_of_inject {p : P} (hi : Function.Injective p) :
    arrangements (List.finRange 7) (List.ofFn p) := by
  refine ⟨List.pairwise_iff_getElem.mpr ?_, by simp, fun {x} _ => List.mem_finRange x⟩
  intro i j hi' hj' hlt heq
  rw [List.getElem_ofFn, List.getElem_ofFn] at heq
  exact Nat.ne_of_lt hlt (congrArg Fin.val (hi heq))

private theorem perm_of_inject {p : P} (hi : Function.Injective p) : Perm p := by
  have onto : ∀ x : Pt, ∃ y, p y = x := by
    intro x
    apply List.mem_ofFn.mp
    apply Classical.byContradiction
    intro h
    have nd := List.nodup_cons.mpr ⟨h, (arr_of_inject hi).1⟩
    have bad := nd.length_le_of_subset (l₂ := List.finRange 7) (fun {z} _ => List.mem_finRange z)
    simp at bad
  let q : P := fun x => (onto x).choose
  have hq (x : Pt) : p (q x) = x := (onto x).choose_spec
  exact ⟨q, funext hq, funext (fun x => hi (hq (p x)))⟩

theorem perm_size : Size Perm 5040 := by
  have size := arrange_size 7 (List.finRange 7) List.length_finRange (List.nodup_finRange _)
  have hm := size.map toFun (by
    intro x hx y hy he
    have eq := congrArg List.ofFn he
    rw [restore x (hx.2.1.trans List.length_finRange),
      restore y (hy.2.1.trans List.length_finRange)] at eq
    exact eq)
  apply hm.congr
  intro p
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact perm_of_inject (inject_of_arr hl)
  · rintro ⟨q, _, hq⟩
    refine ⟨List.ofFn p, arr_of_inject (inv_injective hq), ?_⟩
    funext i
    have hi : i.val < (List.ofFn p).length := by simp
    unfold toFun
    rw [getElem!_pos (List.ofFn p) _ hi, List.getElem_ofFn]

abbrev Family := P → Prop

noncomputable def inv (p : P) : P := by
  classical
  exact if h : Perm p then h.choose else e

theorem inv_eq {p q : P} (pq : mul p q = e) (qp : mul q p = e) : inv p = q := by
  have hp : Perm p := ⟨q, pq, qp⟩
  unfold inv
  rw [dite_eq_left hp]
  exact funext fun i => inv_injective qp
    ((congrFun hp.choose_spec.1 i).trans (congrFun pq i).symm)

theorem inv_spec {p : P} (hp : Perm p) : mul p (inv p) = e ∧ mul (inv p) p = e := by
  obtain ⟨q, pq, qp⟩ := hp
  rw [inv_eq pq qp]
  exact ⟨pq, qp⟩

def act (p : P) (X : Family) : Family := fun a => X (Conj (inv p) p a)

theorem act_mul {p q : P} (hp : Perm p) (hq : Perm q) (X : Family) :
    act (mul p q) X = act p (act q X) := by
  obtain ⟨pu, up⟩ := inv_spec hp
  obtain ⟨qv, vq⟩ := inv_spec hq
  have h₁ : mul (mul p q) (mul (inv q) (inv p)) = e := by
    change mul p (mul (mul q (inv q)) (inv p)) = e
    rw [qv]
    exact pu
  have h₂ : mul (mul (inv q) (inv p)) (mul p q) = e := by
    change mul (inv q) (mul (mul (inv p) p) q) = e
    rw [up]
    exact vq
  unfold act
  rw [inv_eq h₁ h₂]
  rfl

theorem act_id (X : Family) : act e X = X := by
  unfold act
  rw [inv_eq (p := e) (q := e) rfl rfl]
  rfl

theorem act_cancel {p q : P} (pq : mul p q = e) (qp : mul q p = e) (X : Family) :
    act p (act q X) = X := by
  rw [← act_mul (p := p) (q := q) ⟨q, pq, qp⟩ ⟨p, qp, pq⟩, pq, act_id]

theorem act_injective {p : P} (hp : Perm p) : Function.Injective (act p) := by
  obtain ⟨q, pq, qp⟩ := hp
  intro S T h
  have hh := congrArg (act q) h
  rw [act_cancel qp pq, act_cancel qp pq] at hh
  exact hh

theorem act_support {p : P} (hp : Perm p) (X : Family) :
    Support (act p X) = act p (Support X) := by
  obtain ⟨q, pq, qp⟩ := hp
  unfold act
  rw [inv_eq pq qp]
  have he : Conj q p e = e := qp
  have he' : Conj p q e = e := pq
  funext x
  apply propext
  constructor
  · rintro ⟨hx, h | ⟨b, hb, xb, bx⟩⟩
    · exact ⟨fun hh => hx (by rw [← conj_cancel pq x, hh, he']), Or.inl h⟩
    · refine ⟨fun hh => hx (by rw [← conj_cancel pq x, hh, he']),
        Or.inr ⟨Conj q p b, hb, ?_, ?_⟩⟩
      · rw [← conj_mul pq, xb, he]
      · rw [← conj_mul pq, bx, he]
  · rintro ⟨hx, h | ⟨b, hb, xb, bx⟩⟩
    · exact ⟨fun hh => hx (hh.symm ▸ he), Or.inl h⟩
    · refine ⟨fun hh => hx (hh.symm ▸ he), Or.inr ⟨Conj p q b, ?_, ?_, ?_⟩⟩
      · change X (Conj q p (Conj p q b))
        rw [conj_cancel qp]
        exact hb
      · have hh := congrArg (Conj p q) xb
        rw [conj_mul qp, conj_cancel pq, he'] at hh
        exact hh
      · have hh := congrArg (Conj p q) bx
        rw [conj_mul qp, conj_cancel pq, he'] at hh
        exact hh

theorem orbit_iff (S T : Family) :
    SameOrbit S T ↔ ∃ p, Perm p ∧ act p (Support S) = Support T := by
  constructor
  · rintro ⟨p, q, pq, qp, eq⟩
    refine ⟨p, ⟨q, pq, qp⟩, ?_⟩
    unfold act
    rw [inv_eq pq qp]
    funext x
    apply propext
    rw [eq, conj_cancel pq]
  · rintro ⟨p, ⟨q, pq, qp⟩, eq⟩
    refine ⟨p, q, pq, qp, fun x => ?_⟩
    rw [← eq, act, inv_eq pq qp, conj_cancel qp]

def Stab (S : Family) (p : P) := Perm p ∧ act p (Support S) = Support S

theorem orbit_size {S : Family} {b m : Nat} (hb : 0 < b)
    (stab : Size (Stab S) b) (fiber : Size (fun X => Support X = Support S) m) :
    Size (SameOrbit S) (5040 / b * m) := by
  have h : Size (fun Y => ∃ p, Perm p ∧ act p (Support S) = Y) (5040 / b) := by
    apply perm_size.image (fun p => act p (Support S)) hb
    intro p hp
    obtain ⟨q, pq, qp⟩ := hp
    have hp : Perm p := ⟨q, pq, qp⟩
    have hq : Perm q := ⟨p, qp, pq⟩
    have inj : Function.Injective (mul p) := fun _ _ eq =>
      funext fun i => inv_injective qp (congrFun eq i)
    apply (stab.map (mul p) (fun _ _ _ _ he => inj he)).congr
    intro r
    constructor
    · rintro ⟨u, ⟨hu, hfix⟩, rfl⟩
      exact ⟨perm_mul hp hu, by rw [act_mul hp hu, hfix]⟩
    · rintro ⟨hr, eq⟩
      refine ⟨mul q r, ⟨perm_mul hq hr, ?_⟩, ?_⟩
      · rw [act_mul hq hr, eq, act_cancel qp pq]
      · change mul (mul p q) r = _
        rw [pq]
        rfl
  have ht := h.fibers (m := m) (fun Y X => Support X = Y)
    (fun _ _ _ _ _ e₁ e₂ => e₁.symm.trans e₂) (by
      rintro _ ⟨p, ⟨q, pq, qp⟩, rfl⟩
      have hp : Perm p := ⟨q, pq, qp⟩
      have hq : Perm q := ⟨p, qp, pq⟩
      apply (fiber.map (act p) (fun _ _ _ _ he => act_injective hp he)).congr
      intro X
      constructor
      · rintro ⟨Z, hz, rfl⟩
        rw [act_support hp, hz]
      · intro eq
        exact ⟨act q X, by rw [act_support hq, eq, act_cancel qp pq], act_cancel pq qp _⟩)
  apply ht.congr
  intro T
  rw [orbit_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, eq⟩
    exact ⟨p, hp, eq.symm⟩
  · rintro ⟨p, hp, eq⟩
    exact ⟨Support T, ⟨p, hp, eq⟩, rfl⟩

def add (F : Family) (p : P) : Family := fun x => F x ∨ x = p
def pair (F : Family) (p q : P) : Family := fun x => F x ∨ x = p ∨ x = q
def Fixed (F : Family) := ∀ x, F x → x ≠ e ∧ mul x x = e
def Reduced (T X : Family) := ¬ X e ∧ Support X = T

private theorem inv_unique {x a b : P} (xa : mul x a = e) (bx : mul b x = e) : a = b := by
  calc
    a = mul (mul b x) a := by rw [bx]; rfl
    _ = mul b (mul x a) := rfl
    _ = b := by rw [xa]; rfl

private theorem support_fixed {F : Family} (hf : Fixed F) : Support F = F := by
  funext x
  apply propext
  constructor
  · rintro ⟨_, hx | ⟨b, hb, _, bx⟩⟩
    · exact hx
    · exact (inv_unique bx (hf b hb).2).symm ▸ hb
  · exact fun hx => ⟨(hf x hx).1, Or.inl hx⟩

private theorem support_add {F : Family} {p q : P} (hp : p ≠ e) (hq : q ≠ e)
    (pq : mul p q = e) (qp : mul q p = e) : Support (add F p) = pair (Support F) p q := by
  funext x
  apply propext
  constructor
  · rintro ⟨hne, (hx | hx) | ⟨b, hb | rfl, xb, bx⟩⟩
    · exact Or.inl ⟨hne, Or.inl hx⟩
    · exact Or.inr (Or.inl hx)
    · exact Or.inl ⟨hne, Or.inr ⟨b, hb, xb, bx⟩⟩
    · exact Or.inr (Or.inr (inv_unique bx qp))
  · rintro (hx | rfl | rfl)
    · exact ⟨hx.1, signed_subset (fun _ ha => Or.inl ha) hx.2⟩
    · exact ⟨hp, Or.inl (Or.inr rfl)⟩
    · exact ⟨hq, Or.inr ⟨p, Or.inr rfl, qp, pq⟩⟩

private theorem fixed_in {T X : Family} (ht : Support X = T) {x : P}
    (hx : T x) (xx : mul x x = e) : X x := by
  rw [← ht] at hx
  rcases hx.2 with h | ⟨b, hb, xb, _⟩
  · exact h
  · exact inv_unique xb xx ▸ hb

private theorem reduced_fixed {F : Family} (hf : Fixed F) : Size (Reduced F) 1 := by
  apply (Size.one F).congr
  intro X
  constructor
  · rintro rfl
    exact ⟨fun h => (hf e h).1 rfl, support_fixed hf⟩
  · rintro ⟨he, ht⟩
    funext x
    exact propext
      ⟨fun hx => ht ▸ (show Support X x from ⟨fun h => he (h ▸ hx), Or.inl hx⟩),
       fun hx => fixed_in ht hx (hf _ hx).2⟩

private theorem reduced_pair {F : Family} {p q : P} (hf : Fixed F)
    (hp : p ≠ e) (hq : q ≠ e) (hne : p ≠ q) (pq : mul p q = e) (qp : mul q p = e) :
    Size (Reduced (pair F p q)) 3 := by
  have np : ¬ F p := fun h => hne (inv_unique (hf _ h).2 qp)
  have nq : ¬ F q := fun h => hne (inv_unique qp (hf _ h).2)
  have nfp : ¬ add F p q := fun h => h.elim nq hne.symm
  have nfq : ¬ add F q p := fun h => h.elim np hne
  have Q : pair F p q q := Or.inr (Or.inr rfl)
  have P' : pair F p q p := Or.inr (Or.inl rfl)
  have distinct : [add F p, add F q, pair F p q].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil]
    exact ⟨fun h => h.elim (fun e => nfp (e.symm ▸ (show add F q q from Or.inr rfl)))
      (fun e => nfp (e.symm ▸ Q)), (fun e => nfq (e.symm ▸ P')), id, trivial⟩
  have ne : ¬ F e := fun he => (hf _ he).1 rfl
  have addp : Support (add F p) = pair F p q := by
    rw [support_add hp hq pq qp, support_fixed hf]
  have addq : Support (add F q) = pair F p q := by
    rw [support_add hq hp qp pq, support_fixed hf]
    funext x
    simp only [pair, or_comm (a := x = q) (b := x = p)]
  have both : Support (pair F p q) = pair F p q := by
    have swap : pair F p q = add (add F p) q := by
      funext x
      simp only [pair, add, or_assoc]
    rw [swap, support_add hq hp qp pq, addp, ← swap]
    funext x
    simp only [pair]
    apply propext
    exact ⟨fun h => h.elim id (fun hh => Or.inr hh.symm), Or.inl⟩
  refine ⟨_, distinct, rfl, fun X => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun h => h.elim ne hp.symm, addp⟩
    · exact ⟨fun h => h.elim ne hq.symm, addq⟩
    · exact ⟨fun h => h.elim ne (fun hh => hh.elim hp.symm hq.symm), both⟩
  · rintro ⟨he, ht⟩
    have low : ∀ x, F x → X x := fun x hx => fixed_in ht (Or.inl hx) (hf _ hx).2
    have up (x : P) (hx : X x) : pair F p q x := by
      rw [← ht]
      exact ⟨fun h => he (h ▸ hx), Or.inl hx⟩
    have alt : X p ∨ X q := by
      have h : Support X p := by rw [ht]; exact P'
      rcases h.2 with h | ⟨b, hb, pb, _⟩
      · exact Or.inl h
      · exact Or.inr (inv_unique pb qp ▸ hb)
    by_cases px : X p
    · by_cases qx : X q
      · right; right
        funext x
        exact propext ⟨up x, fun h => h.elim (low x)
          (fun hh => hh.elim (fun he => he.symm ▸ px) (fun he => he.symm ▸ qx))⟩
      · left
        funext x
        apply propext
        refine ⟨fun hx => (up x hx).elim Or.inl (fun h => Or.inr (h.resolve_right ?_)),
          fun h => h.elim (low x) (fun he => he.symm ▸ px)⟩
        exact fun he => qx (he ▸ hx)
    · right; left
      funext x
      apply propext
      refine ⟨fun hx => (up x hx).elim Or.inl (fun h => Or.inr (h.resolve_left ?_)),
        fun h => h.elim (low x) (fun he => he.symm ▸ alt.resolve_left px)⟩
      exact fun he => px (he ▸ hx)

private theorem include_id {T : Family} {n : Nat} (h : Size (Reduced T) n) :
    Size (fun X => Support X = T) (n+n) := by
  have rm (X : Family) (hne : ¬X e) : ∀ x, (add X e x ∧ x ≠ e) ↔ X x := by
    intro x
    exact ⟨fun hx => hx.1.resolve_right hx.2, fun hx => ⟨Or.inl hx, fun he => hne (he ▸ hx)⟩⟩
  have addE (X : Family) : Support (add X e) = Support X := by
    funext x
    apply propext
    constructor
    · rintro ⟨hx, (h | h) | ⟨b, hb | rfl, xb, bx⟩⟩
      · exact ⟨hx, Or.inl h⟩
      · exact False.elim (hx h)
      · exact ⟨hx, Or.inr ⟨b, hb, xb, bx⟩⟩
      · exact False.elim (hx xb)
    · exact fun hx => ⟨hx.1, signed_subset (fun _ ha => Or.inl ha) hx.2⟩
  have hadd := h.map (fun X => add X e) (by
    intro X hx Y hy eq
    funext x
    apply propext
    rw [← rm X hx.1, ← rm Y hy.1, eq])
  have all := h.union hadd (by
    rintro _ hx ⟨X, _, rfl⟩
    exact hx.1 (Or.inr rfl))
  apply all.congr
  intro X
  constructor
  · rintro (h | ⟨Y, hy, rfl⟩)
    · exact h.2
    · exact (addE _).trans hy.2
  · intro ht
    by_cases he : X e
    · let Y : Family := fun x => X x ∧ x ≠ e
      have eq : add Y e = X := by
        funext x
        apply propext
        by_cases hx : x = e
        · subst x
          exact ⟨fun _ => he, fun _ => Or.inr rfl⟩
        · simp [Y, add, hx]
      exact Or.inr ⟨Y, ⟨fun h => h.2 rfl, by rw [← addE Y, eq, ht]⟩, eq⟩
    · exact Or.inl ⟨he, ht⟩

private theorem seven {f g : P}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) (h₃ : f 3 = g 3)
    (h₄ : f 4 = g 4) (h₅ : f 5 = g 5) (h₆ : f 6 = g 6) : f = g := by
  funext i
  have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 :=
    (show ∀ j : Pt, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by decide) i
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def same (p q : P) : Bool :=
  p 0 == q 0 && p 1 == q 1 && p 2 == q 2 && p 3 == q 3 &&
  p 4 == q 4 && p 5 == q 5 && p 6 == q 6

theorem same_iff (p q : P) : same p q = true ↔ p = q := by
  constructor
  · simp only [same, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
    exact seven h₀ h₁ h₂ h₃ h₄ h₅ h₆
  · rintro rfl
    simp [same]

local instance : DecidableEq P := fun p q => decidable_of_iff _ (same_iff p q)

private def fits (X Y : List P) (h : P) : Bool :=
  (X.all fun x => Y.any fun y => same (mul h x) (mul y h)) &&
  (Y.all fun y => X.any fun x => same (mul h x) (mul y h))

private theorem fits_iff (X Y : List P) {h : P} (hp : Perm h) :
    fits X Y h = true ↔ act h (pick X) = pick Y := by
  obtain ⟨k, hk, kh⟩ := hp
  have test (x y : P) : mul h x = mul y h ↔ x = Conj k h y := by
    constructor
    · intro he
      change x = mul k (mul y h)
      rw [← he, ← mul_assoc, kh]
      rfl
    · rintro rfl
      change mul (mul h k) (mul y h) = _
      rw [hk]
      rfl
  unfold act
  simp only [fits, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, same_iff,
    test, inv_eq hk kh]
  constructor
  · rintro ⟨h₁, h₂⟩
    funext y
    apply propext
    constructor
    · intro hy
      obtain ⟨z, hz, eq⟩ := h₁ _ hy
      have eq' := congrArg (Conj h k) eq
      rw [conj_cancel hk, conj_cancel hk] at eq'
      exact eq'.symm ▸ hz
    · intro hy
      obtain ⟨x, hx, eq⟩ := h₂ _ hy
      exact eq ▸ hx
  · intro he
    constructor
    · intro x hx
      refine ⟨Conj h k x, ?_, (conj_cancel kh x).symm⟩
      change pick Y _
      rw [← he]
      change pick X (Conj k h (Conj h k x))
      rw [conj_cancel kh]
      exact hx
    · intro y hy
      change pick Y y at hy
      rw [← he] at hy
      exact ⟨_, hy, rfl⟩

/-- Paths from the point 0 along three selected permutations suffice to
reconstruct every possible simultaneous intertwiner. -/
private structure Frame (X : List P) where
  a : P
  b : P
  c : P
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  build : P → P → P → Pt → P
  identity : ∀ h u v w, mul h a = mul u h → mul h b = mul v h → mul h c = mul w h →
    h = build u v w (h 0)

private def checkMaps {X : List P} (fr : Frame X) (Y allowed : List P) : Bool :=
  Y.all fun u => Y.all fun v => Y.all fun w => [0,1,2,3,4,5,6].all fun i =>
    let h := fr.build u v w i
    !fits X Y h || allowed.any (same h)

private theorem bound {X Y allowed : List P} {h : P} (fr : Frame X)
    (hc : checkMaps fr Y allowed = true) (hf : fits X Y h = true) : h ∈ allowed := by
  have f := hf
  simp only [fits, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, same_iff] at hf
  obtain ⟨u, hu, he⟩ := hf.1 _ fr.ha
  obtain ⟨v, hv, he'⟩ := hf.1 _ fr.hb
  obtain ⟨w, hw, he''⟩ := hf.1 _ fr.hc
  have mem : h 0 ∈ ([0,1,2,3,4,5,6] : List Pt) :=
    (show ∀ j : Pt, j ∈ ([0,1,2,3,4,5,6] : List Pt) by decide) _
  simp only [checkMaps, List.all_eq_true] at hc
  have ok := hc u hu v hv w hw _ mem
  rw [← fr.identity h u v w he he' he'', f] at ok
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, same_iff] at ok
  obtain ⟨x, hx, hx'⟩ := ok
  exact hx'.symm ▸ hx

private theorem stab_size {S : Family} {X allowed : List P} (hs : Support S = pick X)
    (fr : Frame X) (hc : checkMaps fr X allowed = true) (hd : allowed.Nodup)
    (hv : allowed.all (fun p => same (mul p p) e && fits X X p) = true) :
    Size (Stab S) allowed.length := by
  refine ⟨_, hd, rfl, fun p => ?_⟩
  unfold Stab
  rw [hs]
  constructor
  · intro hp
    have ok := List.all_eq_true.mp hv p hp
    simp only [Bool.and_eq_true, same_iff] at ok
    have perm : Perm p := ⟨p, ok.1, ok.1⟩
    exact ⟨perm, (fits_iff X X perm).mp ok.2⟩
  · rintro ⟨hp, he⟩
    exact bound fr hc ((fits_iff X X hp).mpr he)

private theorem separate {S T : Family} {X Y : List P} (hs : Support S = pick X)
    (ht : Support T = pick Y) (fr : Frame X) (hc : checkMaps fr Y [] = true) : ¬ SameOrbit S T := by
  rw [orbit_iff]
  rintro ⟨p, hp, he⟩
  rw [hs, ht] at he
  exact List.not_mem_nil (bound fr hc ((fits_iff X Y hp).mpr he))

private theorem with_pair {F S : Family} {p q : P} (hf : Fixed F)
    (hs : S = add F p) (hp : p ≠ e) (hq : q ≠ e) (hne : p ≠ q)
    (pq : mul p q = e) (qp : mul q p = e) :
    Support S = pair F p q ∧ Size (fun X => Support X = Support S) 6 := by
  have eq : Support S = pair F p q := by
    rw [hs, support_add hp hq pq qp, support_fixed hf]
  rw [eq]
  exact ⟨rfl, include_id (reduced_pair hf hp hq hne pq qp)⟩

private theorem without_pair {F : Family} (hf : Fixed F) :
    Support F = F ∧ Size (fun X => Support X = Support F) 2 := by
  rw [support_fixed hf]
  exact ⟨rfl, include_id (reduced_fixed hf)⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 0



def rep0 : Family := pick [p0124365, p1230546]

private def letters0 : List P := [p0124365, p1230546, p3012546]

private theorem info0 : Support rep0 = pick letters0 ∧
    Size (fun X => Support X = Support rep0) 6 := by
  have fixed : Fixed (pick [p0124365]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl <;> decide +kernel
  have gen : rep0 = add (pick [p0124365]) p1230546 := by
    funext x
    simp only [rep0, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365]) p1230546 p3012546 = pick letters0 := by
    funext x
    simp only [letters0, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p3012546) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame0 : Frame letters0 where
  a := p0124365
  b := p1230546
  c := p0124365
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v _ i => perm7 i (v i) (v (v i)) (v (v (v i))) (u (v (v (v i)))) (v (u (v (v (v i))))) (u (v (u (v (v (v i))))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (v (h 0)) := (congrFun hv 0).trans (congrArg v a0)
    have a2 : h 2 = (v (v (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a3 : h 3 = (v (v (v (h 0)))) := (congrFun hv 2).trans (congrArg v a2)
    have a4 : h 4 = (u (v (v (v (h 0))))) := (congrFun hu 3).trans (congrArg u a3)
    have a5 : h 5 = (v (u (v (v (v (h 0)))))) := (congrFun hv 4).trans (congrArg v a4)
    have a6 : h 6 = (u (v (u (v (v (v (h 0))))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer0 : Size (Stab rep0) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 2 1 0 3 4 5 6])
    info0.1 frame0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size0 : Size (SameOrbit rep0) 15120 :=
  orbit_size (by decide) stabilizer0 info0.2


def rep1 : Family := pick [p0124365, p3450216]

private def letters1 : List P := [p0124365, p3450216, p3540126]

private theorem info1 : Support rep1 = pick letters1 ∧
    Size (fun X => Support X = Support rep1) 6 := by
  have fixed : Fixed (pick [p0124365]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl <;> decide +kernel
  have gen : rep1 = add (pick [p0124365]) p3450216 := by
    funext x
    simp only [rep1, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365]) p3450216 p3540126 = pick letters1 := by
    funext x
    simp only [letters1, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p3540126) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame1 : Frame letters1 where
  a := p0124365
  b := p3450216
  c := p0124365
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v _ i => perm7 i (v (v (v (u (v i))))) (v (u (v i))) (v i) (u (v i)) (v (v (u (v i)))) (u (v (v (u (v i)))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a3 : h 3 = (v (h 0)) := (congrFun hv 0).trans (congrArg v a0)
    have a4 : h 4 = (u (v (h 0))) := (congrFun hu 3).trans (congrArg u a3)
    have a2 : h 2 = (v (u (v (h 0)))) := (congrFun hv 4).trans (congrArg v a4)
    have a5 : h 5 = (v (v (u (v (h 0))))) := (congrFun hv 2).trans (congrArg v a2)
    have a6 : h 6 = (u (v (v (u (v (h 0)))))) := (congrFun hu 5).trans (congrArg u a5)
    have a1 : h 1 = (v (v (v (u (v (h 0)))))) := (congrFun hv 5).trans (congrArg v a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer1 : Size (Stab rep1) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 0 2 1 3 4 5 6])
    info1.1 frame1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size1 : Size (SameOrbit rep1) 15120 :=
  orbit_size (by decide) stabilizer1 info1.2


def rep2 : Family := pick [p0124365, p0213546, p3450216]

private def letters2 : List P := [p0124365, p0213546, p3450216, p3540126]

private theorem info2 : Support rep2 = pick letters2 ∧
    Size (fun X => Support X = Support rep2) 6 := by
  have fixed : Fixed (pick [p0124365, p0213546]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  have gen : rep2 = add (pick [p0124365, p0213546]) p3450216 := by
    funext x
    simp only [rep2, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365, p0213546]) p3450216 p3540126 = pick letters2 := by
    funext x
    simp only [letters2, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p3540126) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame2 : Frame letters2 where
  a := p0124365
  b := p0213546
  c := p3450216
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v w i => perm7 i (w (v (u (w i)))) (w (u (w i))) (w i) (u (w i)) (v (u (w i))) (u (v (u (w i))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a3 : h 3 = (w (h 0)) := (congrFun hw 0).trans (congrArg w a0)
    have a4 : h 4 = (u (w (h 0))) := (congrFun hu 3).trans (congrArg u a3)
    have a5 : h 5 = (v (u (w (h 0)))) := (congrFun hv 4).trans (congrArg v a4)
    have a2 : h 2 = (w (u (w (h 0)))) := (congrFun hw 4).trans (congrArg w a4)
    have a1 : h 1 = (w (v (u (w (h 0))))) := (congrFun hw 5).trans (congrArg w a5)
    have a6 : h 6 = (u (v (u (w (h 0))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer2 : Size (Stab rep2) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 0 2 1 3 4 5 6])
    info2.1 frame2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size2 : Size (SameOrbit rep2) 15120 :=
  orbit_size (by decide) stabilizer2 info2.2


def rep3 : Family := pick [p0124365, p0351426, p1043256]

private def letters3 : List P := [p0124365, p0351426, p1043256]

private theorem info3 : Support rep3 = pick letters3 ∧
    Size (fun X => Support X = Support rep3) 2 := by
  have fixed : Fixed (pick [p0124365, p0351426, p1043256]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  exact without_pair fixed

private def frame3 : Frame letters3 where
  a := p0124365
  b := p0351426
  c := p1043256
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v w i => perm7 i (w i) (w (u (v (w i)))) (v (w i)) (u (v (w i))) (v (w (u (v (w i))))) (u (v (w (u (v (w i))))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (w (h 0)) := (congrFun hw 0).trans (congrArg w a0)
    have a3 : h 3 = (v (w (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a4 : h 4 = (u (v (w (h 0)))) := (congrFun hu 3).trans (congrArg u a3)
    have a2 : h 2 = (w (u (v (w (h 0))))) := (congrFun hw 4).trans (congrArg w a4)
    have a5 : h 5 = (v (w (u (v (w (h 0)))))) := (congrFun hv 2).trans (congrArg v a2)
    have a6 : h 6 = (u (v (w (u (v (w (h 0))))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer3 : Size (Stab rep3) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 6 5 3 2 4 1 0])
    info3.1 frame3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size3 : Size (SameOrbit rep3) 5040 :=
  orbit_size (by decide) stabilizer3 info3.2


def rep4 : Family := pick [p0124365, p1345620]

private def letters4 : List P := [p0124365, p1345620, p6051234]

private theorem info4 : Support rep4 = pick letters4 ∧
    Size (fun X => Support X = Support rep4) 6 := by
  have fixed : Fixed (pick [p0124365]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl <;> decide +kernel
  have gen : rep4 = add (pick [p0124365]) p1345620 := by
    funext x
    simp only [rep4, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365]) p1345620 p6051234 = pick letters4 := by
    funext x
    simp only [letters4, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p6051234) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame4 : Frame letters4 where
  a := p0124365
  b := p1345620
  c := p0124365
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v _ i => perm7 i (v i) (v (v (v (v i)))) (v (v i)) (u (v (v i))) (v (v (v i))) (v (u (v (v i))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (v (h 0)) := (congrFun hv 0).trans (congrArg v a0)
    have a3 : h 3 = (v (v (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a4 : h 4 = (u (v (v (h 0)))) := (congrFun hu 3).trans (congrArg u a3)
    have a5 : h 5 = (v (v (v (h 0)))) := (congrFun hv 3).trans (congrArg v a3)
    have a6 : h 6 = (v (u (v (v (h 0))))) := (congrFun hv 4).trans (congrArg v a4)
    have a2 : h 2 = (v (v (v (v (h 0))))) := (congrFun hv 5).trans (congrArg v a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer4 : Size (Stab rep4) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 1 0 2 6 5 4 3])
    info4.1 frame4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size4 : Size (SameOrbit rep4) 15120 :=
  orbit_size (by decide) stabilizer4 info4.2


def rep5 : Family := pick [p0124365, p0132546, p3420156]

private def letters5 : List P := [p0124365, p0132546, p3420156]

private theorem info5 : Support rep5 = pick letters5 ∧
    Size (fun X => Support X = Support rep5) 2 := by
  have fixed : Fixed (pick [p0124365, p0132546, p3420156]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  exact without_pair fixed

private def frame5 : Frame letters5 where
  a := p0124365
  b := p0132546
  c := p3420156
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v w i => perm7 i (w (u (w i))) (v (w i)) (w i) (u (w i)) (v (u (w i))) (u (v (u (w i))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a3 : h 3 = (w (h 0)) := (congrFun hw 0).trans (congrArg w a0)
    have a4 : h 4 = (u (w (h 0))) := (congrFun hu 3).trans (congrArg u a3)
    have a2 : h 2 = (v (w (h 0))) := (congrFun hv 3).trans (congrArg v a3)
    have a5 : h 5 = (v (u (w (h 0)))) := (congrFun hv 4).trans (congrArg v a4)
    have a1 : h 1 = (w (u (w (h 0)))) := (congrFun hw 4).trans (congrArg w a4)
    have a6 : h 6 = (u (v (u (w (h 0))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer5 : Size (Stab rep5) 1 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6])
    info5.1 frame5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size5 : Size (SameOrbit rep5) 10080 :=
  orbit_size (by decide) stabilizer5 info5.2


def rep6 : Family := pick [p0124365, p0132546, p3520416]

private def letters6 : List P := [p0124365, p0132546, p3520416]

private theorem info6 : Support rep6 = pick letters6 ∧
    Size (fun X => Support X = Support rep6) 2 := by
  have fixed : Fixed (pick [p0124365, p0132546, p3520416]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  exact without_pair fixed

private def frame6 : Frame letters6 where
  a := p0124365
  b := p0132546
  c := p3520416
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v w i => perm7 i (w (v (u (w i)))) (v (w i)) (w i) (u (w i)) (v (u (w i))) (u (v (u (w i))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a3 : h 3 = (w (h 0)) := (congrFun hw 0).trans (congrArg w a0)
    have a4 : h 4 = (u (w (h 0))) := (congrFun hu 3).trans (congrArg u a3)
    have a2 : h 2 = (v (w (h 0))) := (congrFun hv 3).trans (congrArg v a3)
    have a5 : h 5 = (v (u (w (h 0)))) := (congrFun hv 4).trans (congrArg v a4)
    have a1 : h 1 = (w (v (u (w (h 0))))) := (congrFun hw 5).trans (congrArg w a5)
    have a6 : h 6 = (u (v (u (w (h 0))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer6 : Size (Stab rep6) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 1 0 6 5 4 3 2])
    info6.1 frame6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size6 : Size (SameOrbit rep6) 5040 :=
  orbit_size (by decide) stabilizer6 info6.2


def rep7 : Family := pick [p0124365, p0215643, p1032456]

private def letters7 : List P := [p0124365, p0215643, p1032456, p0216534]

private theorem info7 : Support rep7 = pick letters7 ∧
    Size (fun X => Support X = Support rep7) 6 := by
  have fixed : Fixed (pick [p0124365, p1032456]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  have gen : rep7 = add (pick [p0124365, p1032456]) p0215643 := by
    funext x
    simp only [rep7, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365, p1032456]) p0215643 p0216534 = pick letters7 := by
    funext x
    simp only [letters7, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p0216534) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame7 : Frame letters7 where
  a := p0124365
  b := p0215643
  c := p1032456
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v w i => perm7 i (w i) (v (w i)) (w (v (w i))) (u (w (v (w i)))) (v (w (v (w i)))) (v (u (w (v (w i)))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (w (h 0)) := (congrFun hw 0).trans (congrArg w a0)
    have a2 : h 2 = (v (w (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a3 : h 3 = (w (v (w (h 0)))) := (congrFun hw 2).trans (congrArg w a2)
    have a4 : h 4 = (u (w (v (w (h 0))))) := (congrFun hu 3).trans (congrArg u a3)
    have a5 : h 5 = (v (w (v (w (h 0))))) := (congrFun hv 3).trans (congrArg v a3)
    have a6 : h 6 = (v (u (w (v (w (h 0)))))) := (congrFun hv 4).trans (congrArg v a4)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer7 : Size (Stab rep7) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 0 1 2 3 4 6 5])
    info7.1 frame7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size7 : Size (SameOrbit rep7) 15120 :=
  orbit_size (by decide) stabilizer7 info7.2


def rep8 : Family := pick [p0124365, p1235064]

private def letters8 : List P := [p0124365, p1235064, p4012635]

private theorem info8 : Support rep8 = pick letters8 ∧
    Size (fun X => Support X = Support rep8) 6 := by
  have fixed : Fixed (pick [p0124365]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl <;> decide +kernel
  have gen : rep8 = add (pick [p0124365]) p1235064 := by
    funext x
    simp only [rep8, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365]) p1235064 p4012635 = pick letters8 := by
    funext x
    simp only [letters8, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p4012635) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame8 : Frame letters8 where
  a := p0124365
  b := p1235064
  c := p0124365
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v _ i => perm7 i (v i) (v (v i)) (v (v (v i))) (u (v (v (v i)))) (v (v (v (v i)))) (u (v (v (v (v i)))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (v (h 0)) := (congrFun hv 0).trans (congrArg v a0)
    have a2 : h 2 = (v (v (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a3 : h 3 = (v (v (v (h 0)))) := (congrFun hv 2).trans (congrArg v a2)
    have a4 : h 4 = (u (v (v (v (h 0))))) := (congrFun hu 3).trans (congrArg u a3)
    have a5 : h 5 = (v (v (v (v (h 0))))) := (congrFun hv 3).trans (congrArg v a3)
    have a6 : h 6 = (u (v (v (v (v (h 0)))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer8 : Size (Stab rep8) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 2 1 0 4 3 6 5])
    info8.1 frame8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size8 : Size (SameOrbit rep8) 15120 :=
  orbit_size (by decide) stabilizer8 info8.2


def rep9 : Family := pick [p0124365, p1235406]

private def letters9 : List P := [p0124365, p1235406, p5012436]

private theorem info9 : Support rep9 = pick letters9 ∧
    Size (fun X => Support X = Support rep9) 6 := by
  have fixed : Fixed (pick [p0124365]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl <;> decide +kernel
  have gen : rep9 = add (pick [p0124365]) p1235406 := by
    funext x
    simp only [rep9, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365]) p1235406 p5012436 = pick letters9 := by
    funext x
    simp only [letters9, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p5012436) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame9 : Frame letters9 where
  a := p0124365
  b := p1235406
  c := p0124365
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v _ i => perm7 i (v i) (v (v i)) (v (v (v i))) (u (v (v (v i)))) (v (v (v (v i)))) (u (v (v (v (v i)))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (v (h 0)) := (congrFun hv 0).trans (congrArg v a0)
    have a2 : h 2 = (v (v (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a3 : h 3 = (v (v (v (h 0)))) := (congrFun hv 2).trans (congrArg v a2)
    have a4 : h 4 = (u (v (v (v (h 0))))) := (congrFun hu 3).trans (congrArg u a3)
    have a5 : h 5 = (v (v (v (v (h 0))))) := (congrFun hv 3).trans (congrArg v a3)
    have a6 : h 6 = (u (v (v (v (v (h 0)))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer9 : Size (Stab rep9) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 2 1 0 5 6 3 4])
    info9.1 frame9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size9 : Size (SameOrbit rep9) 15120 :=
  orbit_size (by decide) stabilizer9 info9.2


def rep10 : Family := pick [p0124365, p1352406]

private def letters10 : List P := [p0124365, p1352406, p5031426]

private theorem info10 : Support rep10 = pick letters10 ∧
    Size (fun X => Support X = Support rep10) 6 := by
  have fixed : Fixed (pick [p0124365]) := by
    intro x hx
    simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl <;> decide +kernel
  have gen : rep10 = add (pick [p0124365]) p1352406 := by
    funext x
    simp only [rep10, pick, add, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  have eq : pair (pick [p0124365]) p1352406 p5031426 = pick letters10 := by
    funext x
    simp only [letters10, pick, pair, List.mem_cons, List.not_mem_nil, or_false]
    <;> grind
  rw [← eq]
  exact with_pair (q := p5031426) fixed gen (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def frame10 : Frame letters10 where
  a := p0124365
  b := p1352406
  c := p0124365
  ha := by decide +kernel
  hb := by decide +kernel
  hc := by decide +kernel
  build := fun u v _ i => perm7 i (v i) (v (v (v i))) (v (v i)) (u (v (v i))) (v (v (v (v i)))) (u (v (v (v (v i)))))
  identity := by
    intro h u v w hu hv hw
    have a0 : h 0 = h 0 := rfl
    have a1 : h 1 = (v (h 0)) := (congrFun hv 0).trans (congrArg v a0)
    have a3 : h 3 = (v (v (h 0))) := (congrFun hv 1).trans (congrArg v a1)
    have a4 : h 4 = (u (v (v (h 0)))) := (congrFun hu 3).trans (congrArg u a3)
    have a2 : h 2 = (v (v (v (h 0)))) := (congrFun hv 3).trans (congrArg v a3)
    have a5 : h 5 = (v (v (v (v (h 0))))) := (congrFun hv 2).trans (congrArg v a2)
    have a6 : h 6 = (u (v (v (v (v (h 0)))))) := (congrFun hu 5).trans (congrArg u a5)
    exact seven a0 a1 a2 a3 a4 a5 a6

theorem stabilizer10 : Size (Stab rep10) 2 := by
  exact stab_size (allowed := [perm7 0 1 2 3 4 5 6, perm7 1 0 2 5 6 3 4])
    info10.1 frame10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem size10 : Size (SameOrbit rep10) 15120 :=
  orbit_size (by decide) stabilizer10 info10.2

theorem separate_0_1 : ¬ SameOrbit rep0 rep1 :=
  separate info0.1 info1.1 frame0 (by decide +kernel)

theorem separate_2_3 : ¬ SameOrbit rep2 rep3 :=
  separate info2.1 info3.1 frame2 (by decide +kernel)

theorem separate_2_4 : ¬ SameOrbit rep2 rep4 :=
  separate info2.1 info4.1 frame2 (by decide +kernel)

theorem separate_3_4 : ¬ SameOrbit rep3 rep4 :=
  separate info3.1 info4.1 frame3 (by decide +kernel)

theorem separate_5_6 : ¬ SameOrbit rep5 rep6 :=
  separate info5.1 info6.1 frame5 (by decide +kernel)

theorem separate_5_7 : ¬ SameOrbit rep5 rep7 :=
  separate info5.1 info7.1 frame5 (by decide +kernel)

theorem separate_5_8 : ¬ SameOrbit rep5 rep8 :=
  separate info5.1 info8.1 frame5 (by decide +kernel)

theorem separate_5_9 : ¬ SameOrbit rep5 rep9 :=
  separate info5.1 info9.1 frame5 (by decide +kernel)

theorem separate_5_10 : ¬ SameOrbit rep5 rep10 :=
  separate info5.1 info10.1 frame5 (by decide +kernel)

theorem separate_6_7 : ¬ SameOrbit rep6 rep7 :=
  separate info6.1 info7.1 frame6 (by decide +kernel)

theorem separate_6_8 : ¬ SameOrbit rep6 rep8 :=
  separate info6.1 info8.1 frame6 (by decide +kernel)

theorem separate_6_9 : ¬ SameOrbit rep6 rep9 :=
  separate info6.1 info9.1 frame6 (by decide +kernel)

theorem separate_6_10 : ¬ SameOrbit rep6 rep10 :=
  separate info6.1 info10.1 frame6 (by decide +kernel)

theorem separate_7_8 : ¬ SameOrbit rep7 rep8 :=
  separate info7.1 info8.1 frame7 (by decide +kernel)

theorem separate_7_9 : ¬ SameOrbit rep7 rep9 :=
  separate info7.1 info9.1 frame7 (by decide +kernel)

theorem separate_7_10 : ¬ SameOrbit rep7 rep10 :=
  separate info7.1 info10.1 frame7 (by decide +kernel)

theorem separate_8_9 : ¬ SameOrbit rep8 rep9 :=
  separate info8.1 info9.1 frame8 (by decide +kernel)

theorem separate_8_10 : ¬ SameOrbit rep8 rep10 :=
  separate info8.1 info10.1 frame8 (by decide +kernel)

theorem separate_9_10 : ¬ SameOrbit rep9 rep10 :=
  separate info9.1 info10.1 frame9 (by decide +kernel)


/-- The generating sets of a given diameter already covered by the catalogue. -/
def Listed (d : Nat) (S : Family) := Classified reps S ∧ Exact S d

/-- A class is counted as the full predicate of membership in its orbit. -/
def Classes (d : Nat) (C : Family → Prop) := ∃ S, Listed d S ∧ SameOrbit S = C

private theorem class_eq {S T : Family} (h : SameOrbit S T) :
    SameOrbit S = SameOrbit T := by
  funext U
  exact propext ⟨fun ht => h.symm.trans ht, fun hs => h.trans hs⟩

private theorem class_ne {S T : Family} (h : ¬ SameOrbit S T) :
    SameOrbit S ≠ SameOrbit T := by
  intro eq
  exact h (by rw [eq]; exact SameOrbit.refl _)

private theorem from_rep {l : List P} {d : Nat} {S : Family}
    (hl : l ∈ reps) (hex : Exact (pick l) d) (ho : SameOrbit (pick l) S) :
    Listed d S :=
  ⟨Or.inr ⟨l, hl, ho.symm⟩, (exact_orbit ho).mp hex⟩

private theorem disjoint_orbits {R S T : Family}
    (h : ¬ SameOrbit R S) (hr : SameOrbit R T) (hs : SameOrbit S T) : False :=
  h (hr.trans hs.symm)

private theorem wrong_level {R S : Family} {d n : Nat} (h : Exact R n)
    (hs : Exact S d) (ho : SameOrbit S R) (hne : d ≠ n) : False :=
  hne (exact_unique ((exact_orbit ho).mp hs) h)

theorem listed19 (S : Family) : Listed 19 S ↔
    SameOrbit rep0 S ∨ SameOrbit rep1 S := by
  constructor
  · rintro ⟨h | ⟨r, hr, ho⟩, hs⟩
    · exact False.elim (hs.2.2 (diam_mono hs.1.1 (by decide) h))
    · simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact ho.symm
      · right; exact ho.symm
      · exact False.elim (wrong_level witness2 hs ho (by decide))
      · exact False.elim (wrong_level witness3 hs ho (by decide))
      · exact False.elim (wrong_level witness4 hs ho (by decide))
      · exact False.elim (wrong_level witness5 hs ho (by decide))
      · exact False.elim (wrong_level witness6 hs ho (by decide))
      · exact False.elim (wrong_level witness7 hs ho (by decide))
      · exact False.elim (wrong_level witness8 hs ho (by decide))
      · exact False.elim (wrong_level witness9 hs ho (by decide))
      · exact False.elim (wrong_level witness10 hs ho (by decide))
  · rintro (h | h)
    · exact from_rep (by decide +kernel) witness0 h
    · exact from_rep (by decide +kernel) witness1 h

theorem count19 : Size (Listed 19) 30240 := by
  have k1 := size1
  have k0 := size0.union k1 (by
    rintro S h g
    · exact disjoint_orbits separate_0_1 h g)
  exact k0.congr (fun S => (listed19 S).symm)

theorem classes19 : Size (Classes 19) 2 := by
  refine ⟨[SameOrbit rep0, SameOrbit rep1], ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    exact class_ne separate_0_1
  · intro C
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨rep0, from_rep (by decide +kernel) witness0 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep1, from_rep (by decide +kernel) witness1 (SameOrbit.refl _), rfl⟩
    · rintro ⟨S, hs, rfl⟩
      rcases (listed19 S).mp hs with h | h
      · left; exact (class_eq h).symm
      · right; exact (class_eq h).symm

theorem listed18 (S : Family) : Listed 18 S ↔
    SameOrbit rep2 S ∨ SameOrbit rep3 S ∨ SameOrbit rep4 S := by
  constructor
  · rintro ⟨h | ⟨r, hr, ho⟩, hs⟩
    · exact False.elim (hs.2.2 (diam_mono hs.1.1 (by decide) h))
    · simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (wrong_level witness0 hs ho (by decide))
      · exact False.elim (wrong_level witness1 hs ho (by decide))
      · left; exact ho.symm
      · right; left; exact ho.symm
      · right; right; exact ho.symm
      · exact False.elim (wrong_level witness5 hs ho (by decide))
      · exact False.elim (wrong_level witness6 hs ho (by decide))
      · exact False.elim (wrong_level witness7 hs ho (by decide))
      · exact False.elim (wrong_level witness8 hs ho (by decide))
      · exact False.elim (wrong_level witness9 hs ho (by decide))
      · exact False.elim (wrong_level witness10 hs ho (by decide))
  · rintro (h | h | h)
    · exact from_rep (by decide +kernel) witness2 h
    · exact from_rep (by decide +kernel) witness3 h
    · exact from_rep (by decide +kernel) witness4 h

theorem count18 : Size (Listed 18) 35280 := by
  have k4 := size4
  have k3 := size3.union k4 (by
    rintro S h g
    · exact disjoint_orbits separate_3_4 h g)
  have k2 := size2.union k3 (by
    rintro S h (g | g)
    · exact disjoint_orbits separate_2_3 h g
    · exact disjoint_orbits separate_2_4 h g)
  exact k2.congr (fun S => (listed18 S).symm)

theorem classes18 : Size (Classes 18) 3 := by
  refine ⟨[SameOrbit rep2, SameOrbit rep3, SameOrbit rep4], ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, and_true, not_false_eq_true, and_assoc]
    exact ⟨class_ne separate_2_3, class_ne separate_2_4, class_ne separate_3_4⟩
  · intro C
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨rep2, from_rep (by decide +kernel) witness2 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep3, from_rep (by decide +kernel) witness3 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep4, from_rep (by decide +kernel) witness4 (SameOrbit.refl _), rfl⟩
    · rintro ⟨S, hs, rfl⟩
      rcases (listed18 S).mp hs with h | h | h
      · left; exact (class_eq h).symm
      · right; left; exact (class_eq h).symm
      · right; right; exact (class_eq h).symm

theorem listed17 (S : Family) : Listed 17 S ↔
    SameOrbit rep5 S ∨ SameOrbit rep6 S ∨ SameOrbit rep7 S ∨ SameOrbit rep8 S ∨ SameOrbit rep9 S ∨ SameOrbit rep10 S := by
  constructor
  · rintro ⟨h | ⟨r, hr, ho⟩, hs⟩
    · exact False.elim (hs.2.2 (diam_mono hs.1.1 (by decide) h))
    · simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (wrong_level witness0 hs ho (by decide))
      · exact False.elim (wrong_level witness1 hs ho (by decide))
      · exact False.elim (wrong_level witness2 hs ho (by decide))
      · exact False.elim (wrong_level witness3 hs ho (by decide))
      · exact False.elim (wrong_level witness4 hs ho (by decide))
      · left; exact ho.symm
      · right; left; exact ho.symm
      · right; right; left; exact ho.symm
      · right; right; right; left; exact ho.symm
      · right; right; right; right; left; exact ho.symm
      · right; right; right; right; right; exact ho.symm
  · rintro (h | h | h | h | h | h)
    · exact from_rep (by decide +kernel) witness5 h
    · exact from_rep (by decide +kernel) witness6 h
    · exact from_rep (by decide +kernel) witness7 h
    · exact from_rep (by decide +kernel) witness8 h
    · exact from_rep (by decide +kernel) witness9 h
    · exact from_rep (by decide +kernel) witness10 h

theorem count17 : Size (Listed 17) 75600 := by
  have k10 := size10
  have k9 := size9.union k10 (by
    rintro S h g
    · exact disjoint_orbits separate_9_10 h g)
  have k8 := size8.union k9 (by
    rintro S h (g | g)
    · exact disjoint_orbits separate_8_9 h g
    · exact disjoint_orbits separate_8_10 h g)
  have k7 := size7.union k8 (by
    rintro S h (g | g | g)
    · exact disjoint_orbits separate_7_8 h g
    · exact disjoint_orbits separate_7_9 h g
    · exact disjoint_orbits separate_7_10 h g)
  have k6 := size6.union k7 (by
    rintro S h (g | g | g | g)
    · exact disjoint_orbits separate_6_7 h g
    · exact disjoint_orbits separate_6_8 h g
    · exact disjoint_orbits separate_6_9 h g
    · exact disjoint_orbits separate_6_10 h g)
  have k5 := size5.union k6 (by
    rintro S h (g | g | g | g | g)
    · exact disjoint_orbits separate_5_6 h g
    · exact disjoint_orbits separate_5_7 h g
    · exact disjoint_orbits separate_5_8 h g
    · exact disjoint_orbits separate_5_9 h g
    · exact disjoint_orbits separate_5_10 h g)
  exact k5.congr (fun S => (listed17 S).symm)

theorem classes17 : Size (Classes 17) 6 := by
  refine ⟨[SameOrbit rep5, SameOrbit rep6, SameOrbit rep7, SameOrbit rep8, SameOrbit rep9, SameOrbit rep10], ?_, rfl, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, and_true, not_false_eq_true, and_assoc]
    exact ⟨class_ne separate_5_6, class_ne separate_5_7, class_ne separate_5_8, class_ne separate_5_9, class_ne separate_5_10, class_ne separate_6_7, class_ne separate_6_8, class_ne separate_6_9, class_ne separate_6_10, class_ne separate_7_8, class_ne separate_7_9, class_ne separate_7_10, class_ne separate_8_9, class_ne separate_8_10, class_ne separate_9_10⟩
  · intro C
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨rep5, from_rep (by decide +kernel) witness5 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep6, from_rep (by decide +kernel) witness6 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep7, from_rep (by decide +kernel) witness7 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep8, from_rep (by decide +kernel) witness8 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep9, from_rep (by decide +kernel) witness9 (SameOrbit.refl _), rfl⟩
      · exact ⟨rep10, from_rep (by decide +kernel) witness10 (SameOrbit.refl _), rfl⟩
    · rintro ⟨S, hs, rfl⟩
      rcases (listed17 S).mp hs with h | h | h | h | h | h
      · left; exact (class_eq h).symm
      · right; left; exact (class_eq h).symm
      · right; right; left; exact (class_eq h).symm
      · right; right; right; left; exact (class_eq h).symm
      · right; right; right; right; left; exact (class_eq h).symm
      · right; right; right; right; right; exact (class_eq h).symm

theorem catalogue_counts :
    Size (Listed 19) 30240 ∧ Size (Listed 18) 35280 ∧ Size (Listed 17) 75600 ∧
    Size (Classes 19) 2 ∧ Size (Classes 18) 3 ∧ Size (Classes 17) 6 :=
  ⟨count19, count18, count17, classes19, classes18, classes17⟩

end A7.Count

