module

public import A7.Bits

/-!
Reduction from all generating predicates to two finite tasks. First classify
the inclusion-minimal generating lists. Then check each exceptional
representative with one new inverse pair added. All proper extensions of
a set of diameter at most 16 have diameter at most 16 as well.
-/

@[expose] public section

namespace A7

/-- No proper subset of the listed generators generates the group. -/
def MinimalGenerators (l : List P) : Prop :=
  l.Nodup ∧ Generates (pick l) ∧
    ∀ U : P → Prop, (∀ a, U a → a ∈ l) → Generates U → ∀ a, a ∈ l → U a

/-- Either the diameter is at most 16, or the normalized support is conjugate
to the support of a listed representative. -/
def Classified (reps : List (List P)) (S : P → Prop) : Prop :=
  DiamLE S 16 ∨ ∃ r ∈ reps, SameOrbit S (pick r)

variable {S T : P → Prop} {l r : List P} {reps : List (List P)}

private theorem distinct_list (l : List P) :
    ∃ u : List P, u.Nodup ∧ pick u = pick l := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, rfl⟩
  | cons a t ih =>
    obtain ⟨u, hu, eq⟩ := ih
    have mem : ∀ b, b ∈ u ↔ b ∈ t := fun b => iff_of_eq (congrFun eq b)
    by_cases ha : a ∈ u
    · refine ⟨u, hu, ?_⟩
      funext b
      apply propext
      change b ∈ u ↔ b ∈ a :: t
      rw [List.mem_cons, ← mem]
      exact ⟨Or.inr, fun h => h.elim (fun hba => hba.symm ▸ ha) id⟩
    · refine ⟨a :: u, List.nodup_cons.mpr ⟨ha, hu⟩, ?_⟩
      funext b
      exact propext (by simp only [pick, List.mem_cons, mem])

private theorem sublist_of_predicate (hs : ∀ a, S a → a ∈ l) :
    ∃ u, List.Sublist u l ∧ pick u = S := by
  classical
  refine ⟨l.filter (fun a => decide (S a)), List.filter_sublist, ?_⟩
  funext a
  apply propext
  simp only [pick, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨hs a h, h⟩⟩

theorem finite_generators
    (cover : ∀ x, Even x → ∃ i, i < 2520 ∧ row i = x) (hs : Valid S) :
    ∃ l, l.Nodup ∧ pick l = S := by
  have sub : ∀ a, S a → a ∈ (List.range 2520).map row := by
    intro a ha
    obtain ⟨i, hi, h⟩ := cover a (hs a ha)
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h⟩
  obtain ⟨u, _, h⟩ := sublist_of_predicate sub
  obtain ⟨v, hv, eq⟩ := distinct_list u
  exact ⟨v, hv, eq.trans h⟩

theorem minimal_sublist {l : List P} (hd : l.Nodup) (hg : Generates (pick l)) :
    ∃ u, List.Sublist u l ∧ MinimalGenerators u := by
  by_cases h : ∀ U : P → Prop, (∀ a, U a → a ∈ l) → Generates U → ∀ a, a ∈ l → U a
  · exact ⟨l, List.Sublist.refl _, hd, hg, h⟩
  obtain ⟨U, hu⟩ := Classical.not_forall.mp h
  have hu' := not_imp.mp hu
  have hu'' := not_imp.mp hu'.2
  obtain ⟨v, hv, eq⟩ := sublist_of_predicate hu'.1
  have hlen : v.length < l.length := by
    apply Nat.lt_of_not_ge
    intro hn
    have ev := hv.eq_of_length_le hn
    subst v
    exact hu''.2 (fun a ha => eq ▸ (show pick l a from ha))
  have gen : Generates (pick v) := eq.symm ▸ hu''.1
  obtain ⟨u, sub, minimal⟩ := minimal_sublist (hv.nodup hd) gen
  exact ⟨u, sub.trans hv, minimal⟩
termination_by l.length

theorem minimal_generators
    (cover : ∀ x, Even x → ∃ i, i < 2520 ∧ row i = x) (hg : Generates S) :
    ∃ l, MinimalGenerators l ∧ ∀ a, a ∈ l → S a := by
  obtain ⟨u, hu, rfl⟩ := finite_generators cover hg.1
  obtain ⟨l, hl, hm⟩ := minimal_sublist hu hg
  exact ⟨l, hm, fun _ ha => hl.subset ha⟩

theorem signed_cons {a x : P} :
    Signed (pick (a :: l)) x ↔ Signed (pick l) x ∨ x = a ∨ (mul x a = e ∧ mul a x = e) := by
  constructor
  · rintro (hx | ⟨b, hb, hxb, hbx⟩)
    · rcases List.mem_cons.mp hx with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hb with rfl | h
      · exact Or.inr (Or.inr ⟨hxb, hbx⟩)
      · exact Or.inl (Or.inr ⟨b, h, hxb, hbx⟩)
  · rintro (hx | rfl | ⟨hxa, hax⟩)
    · exact signed_subset (fun b h => List.mem_cons.mpr (Or.inr h)) hx
    · exact Or.inl (List.mem_cons_self ..)
    · exact Or.inr ⟨a, List.mem_cons_self .., hxa, hax⟩

theorem redundant_cons {a : P} (ha : a = e ∨ Support (pick l) a) :
    SameOrbit (pick (a :: l)) (pick l) := by
  refine ⟨e, e, rfl, rfl, fun x => ?_⟩
  change Support (pick (a :: l)) x ↔ Support (pick l) x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    rcases signed_cons.mp hx.2 with hs | eq | ⟨hxa, hax⟩
    · exact hs
    · subst x
      exact (ha.resolve_left hx.1).2
    rcases ha with rfl | ⟨_, hs⟩
    · exact False.elim (hx.1 hxa)
    rcases hs with hs | ⟨b, hb, hab, _⟩
    · exact Or.inr ⟨a, hs, hxa, hax⟩
    have eq : x = b := calc
      x = mul x (mul a b) := by rw [hab]; rfl
      _ = mul (mul x a) b := rfl
      _ = b := by rw [hxa]; rfl
    exact Or.inl (eq.symm ▸ hb)
  · exact fun hx => ⟨hx.1, signed_cons.mpr (Or.inl hx.2)⟩

theorem conj_cons {h k : P} (hk : mul h k = e) (kh : mul k h = e)
    (hp : ∀ x, Support (pick l) x ↔ Support (pick r) (Conj h k x)) (a : P) :
    SameOrbit (pick (a :: l)) (pick (Conj h k a :: r)) := by
  have hid : Conj h k e = e := hk
  have inj : Function.Injective (Conj h k) := by
    intro x y he
    have he' := congrArg (Conj k h) he
    rwa [conj_cancel kh, conj_cancel kh] at he'
  have lift (x : P) : Conj h k x = e ↔ x = e := by
    exact ⟨fun he => inj (he.trans hid.symm), fun he => by rw [he, hid]⟩
  refine ⟨h, k, hk, kh, fun x => ?_⟩
  have aux {t : List P} {u v : P} : Support (pick (u :: t)) v ↔
      Support (pick t) v ∨ (v ≠ e ∧ (v = u ∨ mul v u = e ∧ mul u v = e)) := by
    rw [Support, signed_cons, and_or_left]
    rfl
  rw [aux, aux, hp, Ne, Ne, lift, ← conj_mul kh, ← conj_mul kh, lift, lift]
  exact or_congr Iff.rfl (and_congr Iff.rfl (or_congr ⟨congrArg _, fun hx => inj hx⟩ Iff.rfl))

theorem Classified.orbit (hc : Classified reps S) (hv : Valid S) (ho : SameOrbit S T) :
    Classified reps T := by
  rcases hc with hd | ⟨t, ht, he⟩
  · exact Or.inl ((diam_iff (valid_orbit ho hv) _).mpr (full_orbit ho ((diam_iff hv _).mp hd)))
  · exact Or.inr ⟨t, ht, ho.symm.trans he⟩

/-- The finite extension check may skip the identity and all letters already
in the normalized support. Only the listed representatives need checking. -/
def ExtensionCheck (reps : List (List P)) : Prop :=
  ∀ r ∈ reps, ∀ a, Even a → a ≠ e → ¬ Support (pick r) a →
    Classified reps (pick (a :: r))

private theorem valid_cons {a : P} (hv : Valid (pick l)) (ha : Even a) :
    Valid (pick (a :: l)) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ha
  · exact hv x h

theorem Classified.cons (he : ExtensionCheck reps) (hv : Valid (pick l))
    (hc : Classified reps (pick l)) {a : P} (ha : Even a) :
    Classified reps (pick (a :: l)) := by
  rcases hc with hd | ⟨t, ht, ho⟩
  · refine Or.inl (diam_support_subset hv (valid_cons hv ha) ?_ hd)
    exact fun _ h => ⟨h.1, signed_cons.mpr (Or.inl h.2)⟩
  have htvalid := valid_orbit ho hv
  obtain ⟨h, k, hk, kh, hp⟩ := ho
  have hv' := even_conj hk kh ha
  have hext : Classified reps (pick (Conj h k a :: t)) := by
    by_cases skip : Conj h k a = e ∨ Support (pick t) (Conj h k a)
    · exact Or.inr ⟨t, ht, redundant_cons skip⟩
    exact he t ht _ hv' (fun q => skip (Or.inl q)) (fun q => skip (Or.inr q))
  exact hext.orbit (valid_cons htvalid hv') (conj_cons hk kh hp a).symm

theorem Classified.extend (he : ExtensionCheck reps) (hc : Classified reps (pick l))
    (hv : Valid (pick l)) (u : List P) (hu : Valid (pick u)) :
    Classified reps (pick (u ++ l)) := by
  induction u with
  | nil => exact hc
  | cons a u ih =>
    have hut : Valid (pick u) := fun x hx => hu x (List.mem_cons.mpr (Or.inr hx))
    have ht : Valid (pick (u ++ l)) :=
      fun x hx => (List.mem_append.mp hx).elim (hut x) (hv x)
    exact Classified.cons he ht (ih hut) (hu a (List.mem_cons_self ..))

/-- Classification of arbitrary generating sets follows from the two finite
checks. The row coverage premise lets one list the elements of a predicate. -/
theorem classification_reduction
    (cover : ∀ x, Even x → ∃ i, i < 2520 ∧ row i = x)
    (minimal : ∀ l, MinimalGenerators l → Classified reps (pick l))
    (extensions : ExtensionCheck reps)
    (hg : Generates S) : Classified reps S := by
  obtain ⟨u, hu, rfl⟩ := finite_generators cover hg.1
  obtain ⟨l, hl, hm⟩ := minimal_sublist hu hg
  have eq : pick (u ++ l) = pick u := by
    funext x
    apply propext
    rw [pick, pick, List.mem_append]
    exact ⟨fun h => h.elim id (fun h => hl.subset h), Or.inl⟩
  have hc := (minimal l hm).extend extensions hm.2.1.1 u hg.1
  rwa [eq] at hc

/-- Once the representatives have diameter at most 19, classification
implies the uniform upper bound. -/
theorem Classified.upper (hc : Classified reps S) (hv : Valid S)
    (bounds : ∀ r ∈ reps, DiamLE (pick r) 19) : DiamLE S 19 := by
  rcases hc with hd | ⟨t, ht, ho⟩
  · exact diam_mono hv (by decide) hd
  have htv := valid_orbit ho hv
  exact (diam_iff hv 19).mpr (full_orbit ho.symm ((diam_iff htv 19).mp (bounds t ht)))

/-- Products of words can be read with the sum of the two length bounds. -/
theorem ball_product {x y : P} {m n : Nat} (hx : Ball S m x) (hy : Ball S n y) :
    Ball S (m+n) (mul x y) := by
  induction n generalizing y with
  | zero =>
    change y = e at hy
    subst y
    exact hx
  | succ n ih =>
    rcases hy with h | ⟨a, ha, h⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨a, ha, ih h⟩

private theorem one_step {a : P} (hv : Valid S) (ha : Signed S a) : Ball S 1 a := by
  rcases ha with ha | ⟨b, hb, hab, _⟩
  · obtain ⟨b, _, hab, hba⟩ := even_inv (hv a ha)
    exact Or.inr ⟨b, Or.inr ⟨a, ha, hba, hab⟩, hab⟩
  · exact Or.inr ⟨b, Or.inl hb, hab⟩

theorem ball_inverse {x y : P} {n : Nat} (hv : Valid S) (hx : Ball S n x)
    (hxy : mul x y = e) : Ball S n y := by
  induction n generalizing x y with
  | zero =>
    change x = e at hx
    subst x
    exact hxy
  | succ n ih =>
    rcases hx with h | ⟨a, ha, h⟩
    · exact Or.inl (ih h hxy)
    obtain ⟨b, _, hab, _⟩ := even_inv (signed_even hv ha)
    have inv : mul (mul x a) (mul b y) = e := by
      change mul x (mul (mul a b) y) = e
      rw [hab]
      exact hxy
    have h' := ball_product (one_step hv ha) (ih h inv)
    rw [Nat.add_comm, ← mul_assoc, hab] at h'
    exact h'

/-- Substituting words for generators preserves reachability, regardless of
the amount by which the lengths increase. -/
theorem replace_generators (hv : Valid T) (hg : Generates S)
    (hs : ∀ a, S a → ∃ m, Ball T m a) : Generates T := by
  have aux {x : P} {n : Nat} (hx : Ball S n x) : ∃ m, Ball T m x := by
    induction n generalizing x with
    | zero => exact ⟨0, hx⟩
    | succ n ih =>
      rcases hx with h | ⟨a, ha, h⟩
      · exact ih h
      obtain ⟨m, hm⟩ := ih h
      have hy : ∃ b, mul a b = e ∧ ∃ k, Ball T k b := by
        rcases ha with ha | ⟨b, hb, hab, _⟩
        · obtain ⟨b, _, hab, _⟩ := even_inv (hg.1 a ha)
          obtain ⟨k, hk⟩ := hs a ha
          exact ⟨b, hab, k, ball_inverse hv hk hab⟩
        · exact ⟨b, hab, hs b hb⟩
      obtain ⟨b, hab, k, hk⟩ := hy
      have h' := ball_product hm hk
      rw [mul_assoc, hab] at h'
      exact ⟨_, h'⟩
  refine ⟨hv, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hg.2 x hx
  exact aux hn

/-- No generator belongs to the subgroup generated by the remaining ones. -/
def Independent (S : P → Prop) : Prop :=
  ∀ a, S a → ∀ n, ¬ Ball (fun x => S x ∧ x ≠ a) n a

theorem Independent.subset (hi : Independent S) (ht : ∀ a, T a → S a) :
    Independent T := by
  intro a ha n h
  exact hi a (ht a ha) n (ball_subset (fun x hx => ⟨ht x hx.1, hx.2⟩) h)

theorem MinimalGenerators.independent (hm : MinimalGenerators l) : Independent (pick l) := by
  intro a ha n h
  let U : P → Prop := fun x => pick l x ∧ x ≠ a
  have hu : Valid U := fun x hx => hm.2.1.1 x hx.1
  have gen : Generates U := by
    apply replace_generators hu hm.2.1
    intro x hx
    by_cases he : x = a
    · subst x
      exact ⟨n, h⟩
    · exact ⟨1, one_step hu (Or.inl ⟨hx, he⟩)⟩
  exact (hm.2.2 U (fun _ hx => hx.1) gen a ha).2 rfl

theorem minimal_iff_independent : MinimalGenerators l ↔
    l.Nodup ∧ Generates (pick l) ∧ Independent (pick l) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.independent⟩, ?_⟩
  rintro ⟨hd, hg, hi⟩
  refine ⟨hd, hg, fun U hu hgen a ha => ?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨n, hn⟩ := hgen.2 a (hg.1 a ha)
  exact hi a ha n (ball_subset (fun x hx => ⟨hu x hx, fun he => h (he ▸ hx)⟩) hn)

end A7
