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
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData018

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_78_435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls435]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_444 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 2 4 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls444]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls444_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_463 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 2 5 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls463]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls463_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_483 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 0 4 2 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls483]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls483_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_498 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 2 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls498]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls498_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls505]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls507]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls511]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls516]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls522]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_540 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 0 2 3 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls540]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 2 0 5 3 6]) 16 :=
  lowBound (l := [ls3, ls78, ls553]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_564 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 3 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls564]) (d := 7)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls564_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls568]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls570]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls577]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls78, ls579]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_607 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 5 0 4 3 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls607]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls607_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls627]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls631]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
