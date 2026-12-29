module

public import A7.Catalog

/-! A minimal counterexample contains no redundant letter. -/
@[expose] public section
namespace A7

structure Bad (S : P → Prop) : Prop where
  gen : Generates S
  minimal : ∀ U, (∀ a, U a → S a) → Generates U → ∀ a, S a → U a
  fail : ¬ Classified reps S

variable {S T : P → Prop} {h k : P}

theorem pre_orbit (hk : mul h k = e) (kh : mul k h = e) (S : P → Prop) :
    SameOrbit S (fun x => S (Conj k h x)) := by
  have hid : Conj h k e = e := hk
  have kid : Conj k h e = e := kh
  refine ⟨h,k,hk,kh, fun a => ?_⟩
  constructor
  · rintro ⟨ha, has⟩
    refine ⟨fun hh => ha (by rw [← conj_cancel kh a, hh, kid]), ?_⟩
    rcases has with hs | ⟨b,hb,hab,hba⟩
    · exact .inl (by dsimp only; rw [conj_cancel kh]; exact hs)
    · exact .inr ⟨Conj h k b, by dsimp only; rw [conj_cancel kh]; exact hb,
        by rw [← conj_mul kh, hab, hid], by rw [← conj_mul kh, hba, hid]⟩
  · rintro ⟨ha, has⟩
    refine ⟨fun hh => ha (by rw [hh,hid]), ?_⟩
    rcases has with hs | ⟨b,hb,hab,hba⟩
    · exact .inl (by rwa [conj_cancel kh] at hs)
    · exact .inr ⟨Conj k h b, hb, by
        have he := congrArg (Conj k h) hab
        rwa [conj_mul hk, conj_cancel kh, kid] at he, by
        have he := congrArg (Conj k h) hba
        rwa [conj_mul hk, conj_cancel kh, kid] at he⟩

theorem Bad.transport (B : Bad S) (hk : mul h k = e) (kh : mul k h = e) :
    Bad (fun x => S (Conj k h x)) := by
  have ho := pre_orbit hk kh S
  have gen := generates_orbit ho B.gen
  refine ⟨gen, ?_, fun hc => B.fail (hc.orbit gen.1 ho.symm)⟩
  intro U hu hg a ha
  have sub : ∀ x, U (Conj h k x) → S x := by
    intro x hx
    have he := hu _ hx
    rwa [conj_cancel kh] at he
  have g := generates_orbit (pre_orbit kh hk U) hg
  have u := B.minimal _ sub g _ ha
  rwa [conj_cancel hk] at u

theorem signed_move {a : P} (hk : mul h k = e) (kh : mul k h = e) (hs : Signed S a) :
    Signed (fun x => S (Conj k h x)) (Conj h k a) := by
  rcases hs with ha | ⟨b,hb,hab,hba⟩
  · exact .inl (by dsimp only; rw [conj_cancel kh]; exact ha)
  · exact .inr ⟨Conj h k b, by dsimp only; rw [conj_cancel kh]; exact hb,
      by rw [← conj_mul kh, hab]; exact hk, by rw [← conj_mul kh, hba]; exact hk⟩

theorem signed_flip {a b : P} (hs : Signed S a) (ab : mul a b = e) (ba : mul b a = e) :
    Signed S b := by
  rcases hs with ha | ⟨c,hc,ac,_⟩
  · exact .inr ⟨a,ha,ba,ab⟩
  · exact .inl ((inv_unique ba ac).symm ▸ hc)

theorem Bad.irred (B : Bad S) {a : P} (ha : S a) (n : Nat) :
    ¬ Ball (fun x => S x ∧ x ≠ a) n a := by
  intro h
  let U : P → Prop := fun x => S x ∧ x ≠ a
  have hv : Valid U := fun x hx => B.gen.1 x hx.1
  have hg : Generates U := by
    refine replace_generators hv B.gen ?_
    intro x hx
    by_cases he : x = a
    · subst x; exact ⟨n,h⟩
    obtain ⟨y,_,hxy,hyx⟩ := even_inv (B.gen.1 _ hx)
    exact ⟨1,.inr ⟨y,.inr ⟨x,⟨hx,he⟩,hyx,hxy⟩,hxy⟩⟩
  exact (B.minimal U (fun _ x => x.1) hg a ha).2 rfl

theorem Bad.contains (B : Bad S) (sub : ∀ x, T x → Signed S x)
    {a : P} (ha : Signed S a) {n : Nat} (reach : Ball T n a) : Signed T a := by
  have tv : Valid T := fun x hx => signed_even B.gen.1 (sub x hx)
  have core : ∀ x, S x → Ball T n x → Signed T x := by
    intro x hx hh
    apply Classical.byContradiction
    intro hn
    have m : ∀ y, Signed T y → Signed (fun z => S z ∧ z ≠ x) y := by
      intro y hy
      have hsy : Signed S y := by
        rcases hy with ht | ⟨z,hz,hyz,hzy⟩
        · exact sub _ ht
        · exact signed_flip (sub _ hz) hzy hyz
      rcases hsy with hs | ⟨z,hz,hyz,hzy⟩
      · exact .inl ⟨hs,fun he => hn (he ▸ hy)⟩
      · exact .inr ⟨z,⟨hz,fun he => hn (he ▸ signed_flip hy hyz hzy)⟩,hyz,hzy⟩
    exact B.irred hx n (ball_signed_subset m hh)
  rcases ha with hs | ⟨b,hb,hab,hba⟩
  · exact core _ hs reach
  · exact signed_flip (core _ hb (ball_inverse tv reach hab)) hba hab

theorem Bad.not_full (B : Bad S) (sub : ∀ x, T x → Signed S x)
    (ht : Generates T) (hc : Classified reps T) : False := by
  have ho : SameOrbit T S := by
    refine ⟨e,e,rfl,rfl,fun a => ?_⟩
    change Support T a ↔ Support S a
    constructor
    · rintro ⟨ha, h | ⟨b,hb,hab,hba⟩⟩
      · exact ⟨ha,sub _ h⟩
      · exact ⟨ha,signed_flip (sub _ hb) hba hab⟩
    · rintro ⟨ha,hs⟩
      obtain ⟨_,hb⟩ := ht.2 _ (signed_even B.gen.1 hs)
      exact ⟨ha,B.contains sub hs hb⟩
  exact B.fail (hc.orbit ht.1 ho)

end A7
