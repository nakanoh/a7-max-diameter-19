module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData012
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_505_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls505, ls516]) (d := 10)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls505, ls517]) (d := 10)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls505, ls522]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_527 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 5 6 4 2 0]) 16 :=
  lowBound (l := [ls3, ls505, ls527]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls527_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls505, ls528]) (d := 10)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls3, ls505, ls529]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_533 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 6 2 5 0 4]) 16 :=
  lowBound (l := [ls3, ls505, ls533]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls533_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_564 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 3 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls505, ls564]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls564_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_565 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 3 0 5 6 2]) 16 :=
  lowBound (l := [ls3, ls505, ls565]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls565_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls505, ls570]) (d := 12)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls505, ls577]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls505, ls579]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_582 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls3, ls505, ls582]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_587 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 5 6 3 0 2]) 16 :=
  lowBound (l := [ls3, ls505, ls587]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls587_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls505, ls591]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_598 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 4 6 5 2 0 3]) 16 :=
  lowBound (l := [ls3, ls505, ls598]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls598_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls505, ls627]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_628 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls505, ls628]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls505, ls635]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
