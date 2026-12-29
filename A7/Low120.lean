module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData018
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_376_519 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 5 2 0 6 4]) 16 :=
  lowBound (l := [ls3, ls376, ls519]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls519_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls376, ls522]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_539 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 6 5 4 0 2]) 16 :=
  lowBound (l := [ls3, ls376, ls539]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls539_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls568]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls376, ls570]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_581 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 4 5 2 6 0 3]) 16 :=
  lowBound (l := [ls3, ls376, ls581]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls581_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls376, ls644]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_691 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 6 3 4 2 5 0]) 16 :=
  lowBound (l := [ls3, ls376, ls691]) (d := 10)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls691_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_695 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 6 3 5 4 2 0]) 16 :=
  lowBound (l := [ls3, ls376, ls695]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls695_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_704 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 6 4 3 5 2 0]) 16 :=
  lowBound (l := [ls3, ls376, ls704]) (d := 10)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls704_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_719 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 6 5 4 3 2 0]) 16 :=
  lowBound (l := [ls3, ls376, ls719]) (d := 10)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls719_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_844 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls844]) (d := 11)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_845 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 0 4 6 5 1]) 16 :=
  lowBound (l := [ls3, ls376, ls845]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls845_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_846 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls3, ls376, ls846]) (d := 7)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_855 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 1 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls376, ls855]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls855_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_864 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 4 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls376, ls864]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls864_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_865 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 4 0 5 6 1]) 16 :=
  lowBound (l := [ls3, ls376, ls865]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls865_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls868]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls870]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
