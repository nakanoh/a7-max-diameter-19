module

public import A7.Counts
public import A7.Extensions
public import A7.Deny0

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open Count

/-- Actual subsets of a given diameter. -/
def atDiameter (d : Nat) (S : Family) : Prop := Exact S d

/-- Classes at a given diameter, realized as predicates. -/
def orbitsAt (d : Nat) (c : Family → Prop) : Prop :=
  ∃ S, Exact S d ∧ SameOrbit S = c

def IsMaximum (d : Nat) : Prop :=
  (∀ S, Generates S → DiamLE S d) ∧ ∃ S, Exact S d


theorem minimal_classification (l : List P) (hm : MinimalGenerators l) :
    Classified reps (pick l) := by
  apply Classical.byContradiction
  intro bad
  exact ban_empty (pick l) ⟨hm.2.1,hm.2.2,bad⟩ (by simp [Present])

theorem exhaustive {S : Family} (hg : Generates S) : Classified reps S :=
  classification_reduction (fun _ => covers) minimal_classification extension_all hg

theorem all_listed (d : Nat) (S : Family) : Exact S d ↔ Listed d S :=
  ⟨fun h => ⟨exhaustive h.1,h⟩,And.right⟩

theorem all_classes (d : Nat) : Classes d = orbitsAt d := by
  funext c
  simp only [Classes, orbitsAt, ← all_listed]

theorem all_sets (d : Nat) : Listed d = atDiameter d :=
  funext fun S => propext (all_listed d S).symm

/-- Sharp maximum, exhaustive classification and both kinds of cardinality. -/
theorem result :
    IsMaximum 19 ∧
    (∀ S, Generates S → Classified reps S) ∧
    (∀ S, Exact S 19 ↔ SameOrbit rep0 S ∨ SameOrbit rep1 S) ∧
    (∀ S, Exact S 18 ↔ SameOrbit rep2 S ∨ SameOrbit rep3 S ∨ SameOrbit rep4 S) ∧
    (∀ S, Exact S 17 ↔ SameOrbit rep5 S ∨ SameOrbit rep6 S ∨ SameOrbit rep7 S ∨
      SameOrbit rep8 S ∨ SameOrbit rep9 S ∨ SameOrbit rep10 S) ∧
    Size (atDiameter 19) 30240 ∧ Size (atDiameter 18) 35280 ∧ Size (atDiameter 17) 75600 ∧
    Size (orbitsAt 19) 2 ∧ Size (orbitsAt 18) 3 ∧ Size (orbitsAt 17) 6 := by
  have c := catalogue_counts
  rw [all_sets,all_sets,all_sets,all_classes,all_classes,all_classes] at c
  exact ⟨⟨fun _ hg => (exhaustive hg).upper hg.1 reps_upper, diameter_at_least_19⟩,
    fun _ => exhaustive, fun S => (all_listed 19 S).trans (listed19 S),
    fun S => (all_listed 18 S).trans (listed18 S),
    fun S => (all_listed 17 S).trans (listed17 S), c⟩

end A7
