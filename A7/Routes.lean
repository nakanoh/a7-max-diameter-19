module

public import A7.Prune

/-! Each patch certifies an exclusion up to simultaneous conjugation
and the independent choice of letter orientations. -/
@[expose] public section
namespace A7

def Eq7 (f g : P) := ∀ a, f a = g a
instance (f g : P) : Decidable (Eq7 f g) := by unfold Eq7; infer_instance

def fits (l t : List P) (h k : P) : Bool :=
  t.all fun a => l.any fun b =>
    decide (Eq7 a (Conj h k b)) ||
    (decide (Eq7 (mul a (Conj h k b)) e) && decide (Eq7 (mul (Conj h k b) a) e))

variable {l t : List P} {m n i j : Nat} {h k : P} {S : P → Prop}

theorem fit_present (hk : mul h k = e) (kh : mul k h = e) (hp : Present S l)
    (hf : fits l t h k = true) : Present (fun x => S (Conj k h x)) t := by
  intro a ha
  obtain ⟨b,hb,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf _ ha)
  have hs := signed_move hk kh (hp b hb)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with he | ⟨u,v⟩
  · rw [show a = Conj h k b from funext he]
    exact hs
  · exact signed_flip hs (funext v) (funext u)

theorem from_block (b : Block t m) (hi : i < 2520) (he : m.testBit i = true) :
    Ban (row i :: t) := by
  intro S B hp
  have hx := b S B (fun _ h' => hp _ (List.mem_cons_of_mem _ h')) i hi
    (hp _ (List.mem_cons_self ..))
  rw [he] at hx
  contradiction

theorem via (b : Ban t) (hk : Eq7 (mul h k) e) (kh : Eq7 (mul k h) e)
    (hf : fits l t h k = true) : Ban l := by
  intro S B hp
  exact b _ (B.transport (funext hk) (funext kh)) (fit_present (funext hk) (funext kh) hp hf)

def dec7 (x : Nat) : P := fun p => ⟨(x >>> (p.val*3)) % 8 % 7,
  Nat.mod_lt _ (by decide)⟩

structure Patch where
  i : Nat
  j : Nat
  f : Nat
  g : Nat
  t : List P
  proof : Ban t

def patch (i j f g : Nat) {t : List P} (p : Ban t) : Patch := ⟨i,j,f,g,t,p⟩

def patchMask : List Patch → Nat
  | [] => 0
  | x :: xs => 2^x.i ||| 2^x.j ||| patchMask xs

def patchOK (l : List P) (a : Patch) : Bool :=
  let h := dec7 a.f
  let k := dec7 a.g
  decide (Eq7 (mul h k) e) && decide (Eq7 (mul k h) e) &&
    decide (Eq7 (mul (row a.i) (row a.j)) e) &&
    decide (Eq7 (mul (row a.j) (row a.i)) e) &&
    fits (row a.i :: l) a.t h k

theorem blockPatch {p : Patch} (h : patchOK l p = true) :
    Block l (2^p.i ||| 2^p.j) := by
  simp only [patchOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk,kh⟩,ab⟩,ba⟩,hf⟩ := h
  have hb := via p.proof hk kh hf
  intro S B hp i _ hs
  have ne : ¬ Signed S (row p.i) := by
    intro hh
    apply hb S B
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hh
    · exact hp _ ha
  have a : p.i ≠ i := by rintro rfl; exact ne hs
  have b : p.j ≠ i := by rintro rfl; exact ne (signed_flip hs (funext ba) (funext ab))
  simp only [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false a, decide_eq_false b]
  rfl

theorem patches (l : List P) (ps : List Patch)
    (h : ps.all (patchOK l) = true) : Block l (patchMask ps) := by
  induction ps with
  | nil => exact block0 l
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    exact (blockPatch h.1).join (ih h.2)

theorem chunk (l : List P) (ps : List Patch) (m : Nat)
    (h : ps.all (patchOK l) = true) (he : patchMask ps = m) : Block l m :=
  he ▸ patches l ps h

end A7
