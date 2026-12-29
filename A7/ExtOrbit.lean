module

public import A7.ExtProof

/-! Small residual cases are checked by explicit simultaneous conjugation,
or by an ordinary breadth-first search on the enlarged list. -/

@[expose] public section

namespace A7

def sameP (x y : P) : Bool := decide (∀ i, x i = y i)

theorem sameP_eq {x y : P} : sameP x y = true ↔ x = y := by
  rw [sameP, decide_eq_true_eq]
  exact ⟨funext, fun h => congrFun h⟩

def inSigned (l : List P) (x : P) : Bool :=
  l.any (fun a => sameP x a || (sameP (mul x a) e && sameP (mul a x) e))

theorem inSigned_correct {x : P} {l : List P} : inSigned l x = true ↔ Signed (pick l) x := by
  simp only [inSigned, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, sameP_eq]
  constructor
  · rintro ⟨a, ha, rfl | h⟩
    · exact Or.inl ha
    · exact Or.inr ⟨a, ha, h⟩
  · rintro (h | ⟨a, ha, h⟩)
    · exact ⟨x, h, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr h⟩

def mapsSigned (h k : P) (s t : List P) : Bool :=
  s.all (fun a => inSigned t (Conj h k a))

private theorem support_map {h k : P} {s t : List P}
    (hk : mul h k = e) (kh : mul k h = e) (hs : mapsSigned h k s t = true)
    {x : P} (hx : Support (pick s) x) : Support (pick t) (Conj h k x) := by
  have hke : Conj k h e = e := kh
  have hhe : Conj h k e = e := hk
  have aux (y : P) (hy : y ∈ s) := inSigned_correct.mp (List.all_eq_true.mp hs y hy)
  refine ⟨fun he => hx.1 ?_, ?_⟩
  · rw [← conj_cancel kh x, he, hke]
  rcases hx.2 with h | ⟨a, ha, hxa, hax⟩
  · exact aux x h
  have l : mul (Conj h k x) (Conj h k a) = e := by rw [← conj_mul kh, hxa, hhe]
  have r : mul (Conj h k a) (Conj h k x) = e := by rw [← conj_mul kh, hax, hhe]
  rcases aux a ha with h | ⟨b, hb, hab, _⟩
  · exact Or.inr ⟨_, h, l, r⟩
  · exact Or.inl ((inv_unique l hab).symm ▸ hb)

theorem verify_orbit {h k : P} {s t : List P}
    (hk : sameP (mul h k) e = true) (kh : sameP (mul k h) e = true)
    (hs : mapsSigned h k s t = true) (ht : mapsSigned k h t s = true) :
    SameOrbit (pick s) (pick t) := by
  rw [sameP_eq] at hk kh
  refine ⟨h, k, hk, kh, fun x => ⟨support_map hk kh hs, fun hx => ?_⟩⟩
  have h' := support_map kh hk ht hx
  rwa [conj_cancel kh] at h'

def ExtensionFor (l : List Step) : Prop :=
  ∀ a, Even a → a ≠ e → ¬ Support (chosen l) a →
    Classified reps (pick (a :: l.map Step.g))

theorem ext_cert {l : List Step} {bad ts : List Nat}
    (hl : ∀ s ∈ l, s.OK) (check : batch l bad ts = true)
    (done : search l 16 ||| bothDirections (extMask ts) = width)
    (rest : ∀ j ∈ bad, Classified reps (pick (row j :: l.map Step.g))) :
    ExtensionFor l := by
  intro a ha _ _
  obtain ⟨j, hj, rfl⟩ := covers ha
  by_cases h : j ∈ bad
  · exact rest j h
  refine Or.inl (via_batch hl ?_ ?_ check done hj (List.mem_cons_self ..) h)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact chosen_valid hl _ hx
  · exact fun _ hx => List.mem_cons.mpr (Or.inr hx)

theorem ext_direct {l : List Step} (hl : ∀ s ∈ l, s.OK) {s : Step} (hs : s.OK)
    (done : search (s :: l) 16 = width) :
    Classified reps (pick (s.g :: l.map Step.g)) := by
  have ok : ∀ t ∈ s :: l, t.OK := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hs
    · exact hl t ht
  refine Or.inl ((diam_iff (chosen_valid ok) 16).mpr ?_)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := covers hx
  exact (search_bit ok _ hi).mp (by rw [done]; exact width_bit hi)

end A7
