module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData015
public import A7.LData017
public import A7.LData023

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_432_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls432, ls985]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_992 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 5 3 4 6 0 1]) 16 :=
  lowBound (l := [ls3, ls432, ls992]) (d := 7)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls992_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_995 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 5 3 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls432, ls995]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls995_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_1002 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls3, ls432, ls1002]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_1016 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 5 6 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls432, ls1016]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls1016_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls432, ls1370]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_2033 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 5 3 6 1 4 2 0]) 16 :=
  lowBound (l := [ls3, ls432, ls2033]) (d := 12)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls2033_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls435, ls505]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls511]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls435, ls516]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls435, ls522]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls568]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls435, ls570]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls435, ls577]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls435, ls579]) (d := 9)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls435, ls627]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls435, ls636]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls640]) (d := 9)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls868]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
