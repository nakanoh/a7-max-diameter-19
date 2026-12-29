module

public import A7.LData000
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData017
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_632 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 3 4 6 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls632]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls632_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls73, ls635]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls640]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls73, ls644]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_649 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 6 0 3 2 4]) 16 :=
  lowBound (l := [ls3, ls73, ls649]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls649_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls73, ls653]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_654 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 6 3 0 4 2]) 16 :=
  lowBound (l := [ls3, ls73, ls654]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls654_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_655 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls3, ls73, ls655]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_674 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 2 0 5 4 3]) 16 :=
  lowBound (l := [ls3, ls73, ls674]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls674_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_680 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 2 4 5 3 0]) 16 :=
  lowBound (l := [ls3, ls73, ls680]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls680_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_681 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 2 5 0 3 4]) 16 :=
  lowBound (l := [ls3, ls73, ls681]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls681_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_686 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 3 0 5 2 4]) 16 :=
  lowBound (l := [ls3, ls73, ls686]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls686_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_691 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 3 4 2 5 0]) 16 :=
  lowBound (l := [ls3, ls73, ls691]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls691_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_693 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 3 5 0 4 2]) 16 :=
  lowBound (l := [ls3, ls73, ls693]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls693_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_695 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 3 5 4 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls695]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls695_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_698 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 4 0 5 3 2]) 16 :=
  lowBound (l := [ls3, ls73, ls698]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls698_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_700 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 4 2 3 5 0]) 16 :=
  lowBound (l := [ls3, ls73, ls700]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_703 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 4 3 2 0 5]) 16 :=
  lowBound (l := [ls3, ls73, ls703]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls703_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_704 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 4 3 5 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls704]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls704_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_713 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 5 2 4 3 0]) 16 :=
  lowBound (l := [ls3, ls73, ls713]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls713_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
