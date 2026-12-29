module

public import A7.LData000
public import A7.LData002
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData021
public import A7.LData026
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_61_503 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 2 6 5 4 0]) 16 :=
  lowBound (l := [ls3, ls61, ls503]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls503_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls505]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls507]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls61, ls516]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls61, ls528]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls3, ls61, ls529]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_536 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 6 4 5 2 0]) 16 :=
  lowBound (l := [ls3, ls61, ls536]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls536_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_538 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 6 5 2 4 0]) 16 :=
  lowBound (l := [ls3, ls61, ls538]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls538_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_543 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 0 3 2 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls543]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls543_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_552 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 0 3 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls552]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls552_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 0 5 3 6]) 16 :=
  lowBound (l := [ls3, ls61, ls553]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_556 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 3 5 6 0]) 16 :=
  lowBound (l := [ls3, ls61, ls556]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls556_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_557 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 3 6 0 5]) 16 :=
  lowBound (l := [ls3, ls61, ls557]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls557_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_558 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls3, ls61, ls558]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_559 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls559]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_560 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 5 6 3 0]) 16 :=
  lowBound (l := [ls3, ls61, ls560]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls560_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_561 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 6 0 3 5]) 16 :=
  lowBound (l := [ls3, ls61, ls561]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls561_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_563 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 2 6 5 0 3]) 16 :=
  lowBound (l := [ls3, ls61, ls563]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls563_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_564 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 3 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls564]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls564_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls568]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
