module

public import A7.Routes
public import A7.Relabel

@[expose] public section
namespace A7

theorem pull {l t : List P} {m : Nat} (w : Rel) (ht : Block t m)
    (hf : fits l t (relF w) (relR w) = true) : Block l (relRun w m) := by
  intro S B hp i hi hs
  obtain ⟨j,hj,eq,bit⟩ := rel_bit w m i hi
  rw [bit]
  apply ht _ (B.transport (relFR w) (relRF w))
    (fit_present (relFR w) (relRF w) hp hf) j hj
  rw [eq]
  exact signed_move (relFR w) (relRF w) hs

end A7
